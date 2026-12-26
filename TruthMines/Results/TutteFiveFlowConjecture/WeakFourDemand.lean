module

public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourOrient

/-!
# Orientations of four marks with demanded incidences

An edge subset `H` carries four marks, two positive and two negative. All statements
assume the parity condition: for every vertex set, the number of edges of `H` leaving it
has the parity of the number of marks inside. This holds when the marks are exactly the
vertices of odd degree in `H`. Under this condition a signed unit function on `H` whose
divergence is the indicator of the positive marks minus the indicator of the negative
marks exists unless a vertex set closed under `H` contains exactly the two positive
marks. Demanding that a chosen incident edge leaves a positive mark, or enters a negative
mark, amounts to deleting that edge and moving the mark to its other end. The
obstructions are then closed vertex sets of the smaller edge set, and they are compared
by taking unions, differences and complements.

An incidence at a mark is an edge of `H` joining the mark to a different vertex. In the
statements with incidences at marks of both signs, an incidence at a positive mark and an
incidence at a negative mark are assumed to be different edges.

The main statements are `exists_orientation_pair`, `exists_orientation_demand_pair` and
`exists_orientation_pairs`. Under the parity condition, when the marks are linked in `H`,
a requirement "one of two incidences agrees" can be met on one pair of equal sign, or on
both pairs, or on one pair together with a single demanded incidence on the other pair
that does not fail alone (`Fail1`). Two single demanded incidences on opposite pairs can
fail together although neither fails alone (`Cross2`), and these statements never require
both.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E} {H : Finset E}

/-- No edge of `H` crosses `W`. -/
def Closed (G : OrientedGraph V E) (H : Finset E) (W : Finset V) : Prop :=
  ∀ e ∈ H, (G.src e ∈ W ↔ G.dst e ∈ W)

/-- The edge `e` joins `a` and `b`. -/
def Joins (G : OrientedGraph V E) (e : E) (a b : V) : Prop :=
  (G.src e = a ∧ G.dst e = b) ∨ (G.src e = b ∧ G.dst e = a)

/-- Two vertices that no closed set separates. -/
def Linked (G : OrientedGraph V E) (H : Finset E) (u v : V) : Prop :=
  ∀ W : Finset V, Closed G H W → (u ∈ W ↔ v ∈ W)

/-- Value of an edge function on `e`, counted outwards from the end `v`. -/
def valueAt (G : OrientedGraph V E) (o : E → ℤ) (v : V) (e : E) : ℤ :=
  if G.src e = v then o e else -o e

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma Joins.symm {e : E} {a b : V} (h : Joins G e a b) : Joins G e b a := Or.symm h

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma Joins.cross_iff {e : E} {a b : V} (h : Joins G e a b) (W : Finset V) :
    (G.src e ∈ W ↔ G.dst e ∈ W) ↔ (a ∈ W ↔ b ∈ W) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · exact ⟨fun h => h.symm, fun h => h.symm⟩

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma Linked.symm {u v : V} (h : Linked G H u v) : Linked G H v u :=
  fun W hW => (h W hW).symm

omit [Fintype V] in
lemma Closed.card_eq_zero {W : Finset V} (h : Closed G H W) :
    (cutEdges G W ∩ H).card = 0 := by
  rw [card_cut_eq_sum]
  exact Finset.sum_eq_zero fun g hg => by simp only [h g hg, ↓reduceIte]

omit [Fintype V] in
lemma closed_of_card_eq_zero {W : Finset V} (h : (cutEdges G W ∩ H).card = 0) :
    Closed G H W := by
  intro e he
  by_contra hne
  have hmem : e ∈ cutEdges G W ∩ H := by
    rw [Finset.mem_inter, mem_cutEdges_iff, CrossesCut]
    exact ⟨by tauto, he⟩
  rw [Finset.card_eq_zero.mp h] at hmem
  exact Finset.notMem_empty e hmem

omit [Fintype E] [DecidableEq E] in
lemma Closed.compl {W : Finset V} (h : Closed G H W) : Closed G H (Finset.univ \ W) := by
  intro e he
  have := h e he
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

omit [Fintype V] [Fintype E] [DecidableEq V] in
lemma Closed.of_erase {e : E} {W : Finset V} (h : Closed G (H.erase e) W)
    (he : G.src e ∈ W ↔ G.dst e ∈ W) : Closed G H W := by
  intro g hg
  by_cases hge : g = e
  · subst hge
    exact he
  · exact h g (Finset.mem_erase.mpr ⟨hge, hg⟩)

/-- Target divergence with positive units at `a, b` and negative units at `c, d`. -/
def target (a b c d : V) (v : V) : ℤ :=
  (if a = v then 1 else 0) + (if b = v then 1 else 0) - (if c = v then 1 else 0) -
    (if d = v then 1 else 0)

omit [Fintype V] in
lemma sum_target (a b c d : V) (W : Finset V) :
    ∑ v ∈ W, target a b c d v = (if a ∈ W then 1 else 0) + (if b ∈ W then 1 else 0) -
      (if c ∈ W then 1 else 0) - (if d ∈ W then 1 else 0) := by
  unfold target
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq W a (fun _ => (1 : ℤ)), Finset.sum_ite_eq W b (fun _ => (1 : ℤ)),
    Finset.sum_ite_eq W c (fun _ => (1 : ℤ)), Finset.sum_ite_eq W d (fun _ => (1 : ℤ))]

omit [Fintype V] in
lemma target_swap_pos (a b c d : V) : target a b c d = target b a c d := by
  funext v
  unfold target
  ring

omit [Fintype V] in
lemma target_swap_neg (a b c d : V) : target a b c d = target a b d c := by
  funext v
  unfold target
  ring

/-- The basic existence statement. Under the parity hypothesis the orientation exists when
no closed set contains both positive marks and neither negative mark. -/
theorem exists_target_orientation (G : OrientedGraph V E) (H : Finset E) (a b c d : V)
    (hpar : ∀ W : Finset V,
      Even ((∑ v ∈ W, target a b c d v) + ((cutEdges G W ∩ H).card : ℤ)))
    (hsep : ∀ W : Finset V, Closed G H W → a ∈ W → b ∈ W → c ∈ W ∨ d ∈ W) :
    ∃ o : E → ℤ, (∀ e ∈ H, o e = 1 ∨ o e = -1) ∧ (∀ e, e ∉ H → o e = 0) ∧
      ∀ v, divergence G o v = target a b c d v := by
  refine exists_orientation G H _ hpar fun W => ?_
  have hp := hpar W
  rw [Int.even_iff] at hp
  rw [sum_target] at hp ⊢
  rw [abs_le]
  by_cases hd : (cutEdges G W ∩ H).card = 0
  · have hcl := closed_of_card_eq_zero hd
    have h₁ := hsep W hcl
    have h₂ := hsep _ hcl.compl
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h₂
    have k₁ : ¬ (a ∈ W ∧ b ∈ W ∧ c ∉ W ∧ d ∉ W) :=
      fun ⟨ha, hb, hc, hd'⟩ => (h₁ ha hb).elim hc hd'
    have k₂ : ¬ (a ∉ W ∧ b ∉ W ∧ c ∈ W ∧ d ∈ W) :=
      fun ⟨ha, hb, hc, hd'⟩ => (h₂ ha hb).elim (fun h => h hc) (fun h => h hd')
    by_cases ha : a ∈ W <;> by_cases hb : b ∈ W <;> by_cases hc : c ∈ W <;>
      by_cases hdd : d ∈ W <;> simp only [ha, hb, hc, hdd, ↓reduceIte] at hp ⊢ <;>
      first
        | omega
        | (exfalso; tauto)
  · split_ifs at hp ⊢ <;> omega

omit [Fintype V] in
/-- Put a deleted edge back with a chosen direction at its end `m`. Let `e ∈ H` join the
different vertices `m` and `w`, and let `o'` be a signed unit function supported on `H`
without `e`. Then `o'` extends to a signed unit function supported on `H` whose value on
`e`, counted outwards from `m`, is a prescribed sign `σ`. The divergence changes by `σ`
at `m` and by `-σ` at `w`. -/
lemma surgery {e : E} {m w : V} (he : e ∈ H) (hj : Joins G e m w) (hmw : m ≠ w) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) {o' : E → ℤ} (hunit : ∀ g ∈ H.erase e, o' g = 1 ∨ o' g = -1)
    (hzero : ∀ g, g ∉ H.erase e → o' g = 0) :
    ∃ o : E → ℤ, (∀ g ∈ H, o g = 1 ∨ o g = -1) ∧ (∀ g, g ∉ H → o g = 0) ∧
      (∀ v, divergence G o v = divergence G o' v +
        σ * ((if m = v then 1 else 0) - (if w = v then 1 else 0))) ∧
      valueAt G o m e = σ ∧ ∀ g, g ≠ e → o g = o' g := by
  have he0 : o' e = 0 := hzero e (Finset.notMem_erase e H)
  refine ⟨fun g => o' g + if g = e then (if G.src e = m then σ else -σ) else 0, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro g hg
    by_cases hge : g = e
    · subst hge
      simp only [he0, zero_add, ↓reduceIte]
      split_ifs <;> omega
    · simpa [hge] using hunit g (Finset.mem_erase.mpr ⟨hge, hg⟩)
  · intro g hg
    have hge : g ≠ e := fun h => hg (h ▸ he)
    have hgH : g ∉ H.erase e := fun h => hg (Finset.mem_of_mem_erase h)
    simp [hge, hzero g hgH]
  · intro v
    rw [divergence_add_single]
    rcases hj with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · simp only [hs, hd, ↓reduceIte]
      split_ifs <;> ring
    · have hne : ¬ w = m := fun h => hmw h.symm
      simp only [hs, hd, hne, ↓reduceIte]
      split_ifs <;> ring
  · unfold valueAt
    rcases hj with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · simp [hs, he0]
    · have hne : ¬ w = m := fun h => hmw h.symm
      simp [hs, hne, he0]
  · intro g hge
    simp [hge]

omit [Fintype V] in
/-- Deleting an edge and moving a unit of the target to its other end preserves the
parity hypothesis. -/
lemma parity_erase {e : E} {m w : V} (he : e ∈ H) (hj : Joins G e m w) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) {t : V → ℤ}
    (hpar : ∀ W : Finset V, Even ((∑ v ∈ W, t v) + ((cutEdges G W ∩ H).card : ℤ)))
    (W : Finset V) :
    Even ((∑ v ∈ W, (t v - σ * ((if m = v then 1 else 0) - (if w = v then 1 else 0)))) +
      ((cutEdges G W ∩ H.erase e).card : ℤ)) := by
  have hp := hpar W
  have hins := card_cut_insert G (Finset.notMem_erase e H) W
  rw [Finset.insert_erase he] at hins
  have hsum : ∑ v ∈ W, (t v - σ * ((if m = v then 1 else 0) - (if w = v then 1 else 0))) =
      (∑ v ∈ W, t v) - σ * ((if m ∈ W then 1 else 0) - (if w ∈ W then 1 else 0)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq W m (fun _ => (1 : ℤ)), Finset.sum_ite_eq W w (fun _ => (1 : ℤ))]
  rw [hsum]
  rw [Int.even_iff] at hp ⊢
  by_cases hm : m ∈ W <;> by_cases hw : w ∈ W
  · have hc : (G.src e ∈ W ↔ G.dst e ∈ W) := (hj.cross_iff W).mpr ⟨fun _ => hw, fun _ => hm⟩
    simp only [hc, hm, hw, ↓reduceIte] at hins ⊢
    rcases hσ with rfl | rfl <;> omega
  · have hc : ¬ (G.src e ∈ W ↔ G.dst e ∈ W) := fun h => hw (((hj.cross_iff W).mp h).mp hm)
    simp only [hc, hm, hw, ↓reduceIte] at hins ⊢
    rcases hσ with rfl | rfl <;> omega
  · have hc : ¬ (G.src e ∈ W ↔ G.dst e ∈ W) := fun h => hm (((hj.cross_iff W).mp h).mpr hw)
    simp only [hc, hm, hw, ↓reduceIte] at hins ⊢
    rcases hσ with rfl | rfl <;> omega
  · have hc : (G.src e ∈ W ↔ G.dst e ∈ W) :=
      (hj.cross_iff W).mpr ⟨fun h => absurd h hm, fun h => absurd h hw⟩
    simp only [hc, hm, hw, ↓reduceIte] at hins ⊢
    rcases hσ with rfl | rfl <;> omega

omit [Fintype V] in
private lemma target_shift_pos (a b c d w v : V) :
    target a b c d v - 1 * ((if a = v then 1 else 0) - (if w = v then 1 else 0)) =
      target w b c d v := by
  unfold target
  ring

omit [Fintype V] in
private lemma target_shift_neg (a b c d x v : V) :
    target a b c d v - (-1) * ((if c = v then 1 else 0) - (if x = v then 1 else 0)) =
      target a b x d v := by
  unfold target
  ring

/-- One demanded incidence at the positive mark `a`. Under the parity hypothesis it can be
met when no set closed under `H` without the edge contains its far end and `b` but neither
negative mark. -/
theorem exists_orientation_one (a b c d : V) {e : E} {w : V} (he : e ∈ H)
    (hj : Joins G e a w) (haw : a ≠ w)
    (hpar : ∀ W : Finset V,
      Even ((∑ v ∈ W, target a b c d v) + ((cutEdges G W ∩ H).card : ℤ)))
    (hsep : ∀ W : Finset V, Closed G (H.erase e) W → w ∈ W → b ∈ W → c ∈ W ∨ d ∈ W) :
    ∃ o : E → ℤ, (∀ g ∈ H, o g = 1 ∨ o g = -1) ∧ (∀ g, g ∉ H → o g = 0) ∧
      (∀ v, divergence G o v = target a b c d v) ∧ valueAt G o a e = 1 := by
  have hpar' : ∀ W : Finset V,
      Even ((∑ v ∈ W, target w b c d v) + ((cutEdges G W ∩ H.erase e).card : ℤ)) := by
    intro W
    have h := parity_erase he hj 1 (Or.inl rfl) hpar W
    simpa only [target_shift_pos] using h
  obtain ⟨o', hu, hz, hd⟩ := exists_target_orientation G (H.erase e) w b c d hpar' hsep
  obtain ⟨o, hu', hz', hd', hv, -⟩ := surgery he hj haw 1 (Or.inl rfl) hu hz
  refine ⟨o, hu', hz', fun v => ?_, hv⟩
  rw [hd' v, hd v, ← target_shift_pos a b c d w v]
  ring

/-- Demanded incidences at the positive mark `a` and at the negative mark `c`. Under the
parity hypothesis both can be met when no set closed under `H` without the two edges
contains `w` and `b` but neither `x` nor `d`. -/
theorem exists_orientation_two (a b c d : V) {e f : E} {w x : V} (he : e ∈ H) (hf : f ∈ H)
    (hef : e ≠ f) (hje : Joins G e a w) (hjf : Joins G f c x) (haw : a ≠ w) (hcx : c ≠ x)
    (hpar : ∀ W : Finset V,
      Even ((∑ v ∈ W, target a b c d v) + ((cutEdges G W ∩ H).card : ℤ)))
    (hsep : ∀ W : Finset V, Closed G ((H.erase e).erase f) W → w ∈ W → b ∈ W →
      x ∈ W ∨ d ∈ W) :
    ∃ o : E → ℤ, (∀ g ∈ H, o g = 1 ∨ o g = -1) ∧ (∀ g, g ∉ H → o g = 0) ∧
      (∀ v, divergence G o v = target a b c d v) ∧ valueAt G o a e = 1 ∧
      valueAt G o c f = -1 := by
  have hfe : f ∈ H.erase e := Finset.mem_erase.mpr ⟨fun h => hef h.symm, hf⟩
  have hpar₁ : ∀ W : Finset V,
      Even ((∑ v ∈ W, target w b c d v) + ((cutEdges G W ∩ H.erase e).card : ℤ)) := by
    intro W
    have h := parity_erase he hje 1 (Or.inl rfl) hpar W
    simpa only [target_shift_pos] using h
  have hpar₂ : ∀ W : Finset V,
      Even ((∑ v ∈ W, target w b x d v) +
        ((cutEdges G W ∩ (H.erase e).erase f).card : ℤ)) := by
    intro W
    have h := parity_erase hfe hjf (-1) (Or.inr rfl) hpar₁ W
    simpa only [target_shift_neg] using h
  obtain ⟨o₂, hu₂, hz₂, hd₂⟩ :=
    exists_target_orientation G ((H.erase e).erase f) w b x d hpar₂ hsep
  obtain ⟨o₁, hu₁, hz₁, hd₁, hv₁, -⟩ := surgery hfe hjf hcx (-1) (Or.inr rfl) hu₂ hz₂
  obtain ⟨o, hu, hz, hd, hv, hsame⟩ := surgery he hje haw 1 (Or.inl rfl) hu₁ hz₁
  refine ⟨o, hu, hz, fun v => ?_, hv, ?_⟩
  · rw [hd v, hd₁ v, hd₂ v, ← target_shift_neg w b c d x v, ← target_shift_pos a b c d w v]
    ring
  · unfold valueAt at hv₁ ⊢
    rw [hsame f (fun h => hef h.symm)]
    exact hv₁

/-- A demanded incidence at `m` fails by itself: a set closed under `H` without its edge
contains the far end `w` and the partner `m'` and none of the three other marks. -/
def Fail1 (G : OrientedGraph V E) (H : Finset E) (e : E) (w m m' n n' : V) : Prop :=
  ∃ W : Finset V, Closed G (H.erase e) W ∧ w ∈ W ∧ m' ∈ W ∧ m ∉ W ∧ n ∉ W ∧ n' ∉ W

/-- Certificate that two demanded incidences at marks `m`, `n` of different pairs fail
together: a set closed under `H` without the two edges contains `m`, `n'` and the far end
`x` of the second edge, and none of `m'`, `n` and the far end `w` of the first edge. -/
def Cross2 (G : OrientedGraph V E) (H : Finset E) (e f : E) (m w m' n x n' : V) : Prop :=
  ∃ W : Finset V, Closed G ((H.erase e).erase f) W ∧ m ∈ W ∧ w ∉ W ∧ m' ∉ W ∧ n ∉ W ∧
    x ∈ W ∧ n' ∈ W

omit [Fintype V] [Fintype E] [DecidableEq V] in
lemma Fail1.swap {e : E} {w m m' n n' : V} (h : Fail1 G H e w m m' n n') :
    Fail1 G H e w m m' n' n := by
  obtain ⟨W, hW, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨W, hW, h₁, h₂, h₃, h₅, h₄⟩

omit [Fintype E] in
lemma Cross2.symm {e f : E} {m w m' n x n' : V} (h : Cross2 G H e f m w m' n x n') :
    Cross2 G H f e n x n' m w m' := by
  obtain ⟨W, hW, hm, hw, hm', hn, hx, hn'⟩ := h
  refine ⟨Finset.univ \ W, ?_, by simp [hn], by simp [hx], by simp [hn'], by simp [hm],
    by simp [hw], by simp [hm']⟩
  rw [Finset.erase_right_comm]
  exact hW.compl

omit [Fintype V] [Fintype E] in
/-- The two incidences of a pair cannot both fail alone when the first mark of the pair
is linked in `H` to a mark of the other pair. -/
lemma fail1_fail1 {e e' : E} {w w' m m' n n' : V} (hj : Joins G e m w)
    (hj' : Joins G e' m' w') (hl : Linked G H m n) :
    Fail1 G H e w m m' n n' → Fail1 G H e' w' m' m n n' → False := by
  rintro ⟨A, hA, hw, hm', -, hn, -⟩ ⟨A', hA', hw', hm2, -, hn2, -⟩
  have hcl : Closed G H (A ∪ A') := by
    intro g hg
    by_cases hge : g = e
    · subst hge
      rw [hj.cross_iff]
      simp [hw, hm2]
    by_cases hge' : g = e'
    · subst hge'
      rw [hj'.cross_iff]
      simp [hm', hw']
    have h1 := hA g (Finset.mem_erase.mpr ⟨hge, hg⟩)
    have h2 := hA' g (Finset.mem_erase.mpr ⟨hge', hg⟩)
    simp only [Finset.mem_union]
    tauto
  rcases Finset.mem_union.mp ((hl _ hcl).mp (Finset.mem_union_right _ hm2)) with h | h
  · exact hn h
  · exact hn2 h

omit [Fintype E] in
/-- Two crossing failures with the same first incidence make it fail alone. -/
lemma cross2_cross2 {e f f' : E} {m w m' n x n' x' : V} (hjf : Joins G f n x)
    (hjf' : Joins G f' n' x') :
    Cross2 G H e f m w m' n x n' → Cross2 G H e f' m w m' n' x' n →
      Fail1 G H e w m m' n n' := by
  rintro ⟨W₁, h₁, hm₁, hw₁, hm'₁, -, hx₁, hn'₁⟩ ⟨W₂, h₂, -, hw₂, hm'₂, -, hx'₂, hn₂⟩
  refine ⟨Finset.univ \ (W₁ ∪ W₂), ?_, by simp [hw₁, hw₂], by simp [hm'₁, hm'₂],
    by simp [hm₁], by simp [hn₂], by simp [hn'₁]⟩
  apply Closed.compl
  intro g hg
  obtain ⟨hge, hgH⟩ := Finset.mem_erase.mp hg
  by_cases hgf : g = f
  · subst hgf
    rw [hjf.cross_iff]
    simp [hx₁, hn₂]
  by_cases hgf' : g = f'
  · subst hgf'
    rw [hjf'.cross_iff]
    simp [hx'₂, hn'₁]
  have k₁ := h₁ g (Finset.mem_erase.mpr ⟨hgf, Finset.mem_erase.mpr ⟨hge, hgH⟩⟩)
  have k₂ := h₂ g (Finset.mem_erase.mpr ⟨hgf', Finset.mem_erase.mpr ⟨hge, hgH⟩⟩)
  simp only [Finset.mem_union]
  tauto

omit [Fintype V] [Fintype E] in
/-- A failure of one incidence and a crossing failure of its partner's incidence make
the incidence of the other pair fail alone, when the edge of that incidence lies in `H`
and differs from the edge of the first. -/
lemma fail1_cross2 {e e' f : E} {m w m' w' n x n' : V} (hje : Joins G e m w)
    (hje' : Joins G e' m' w') (hjf : Joins G f n x) (hf : f ∈ H) (hfe : f ≠ e) :
    Fail1 G H e w m m' n n' → Cross2 G H e' f m' w' m n x n' →
      Fail1 G H f x n n' m m' := by
  rintro ⟨A, hA, hwA, hm'A, -, hnA, hn'A⟩ ⟨W, hW, -, hw'W, hmW, hnW, hxW, hn'W⟩
  have hxA : x ∉ A := by
    have h := hA f (Finset.mem_erase.mpr ⟨hfe, hf⟩)
    rw [hjf.cross_iff] at h
    exact fun hx => hnA (h.mpr hx)
  refine ⟨W \ A, ?_, by simp [hxW, hxA], by simp [hn'W, hn'A], by simp [hnW], by simp [hmW],
    by simp [hm'A]⟩
  intro g hg
  obtain ⟨hgf, hgH⟩ := Finset.mem_erase.mp hg
  by_cases hge : g = e
  · subst hge
    rw [hje.cross_iff]
    simp [hmW, hwA]
  by_cases hge' : g = e'
  · subst hge'
    rw [hje'.cross_iff]
    simp [hm'A, hw'W]
  have k₁ := hA g (Finset.mem_erase.mpr ⟨hge, hgH⟩)
  have k₂ := hW g (Finset.mem_erase.mpr ⟨hgf, Finset.mem_erase.mpr ⟨hge', hgH⟩⟩)
  simp only [Finset.mem_sdiff]
  tauto

/-- One demanded incidence at the positive mark `a` that does not fail alone can be met,
under the parity hypothesis, when `a` is linked to the negative mark `b`. -/
theorem exists_orientation_demand (a a' b b' : V) {e : E} {w : V} (he : e ∈ H)
    (hj : Joins G e a w) (haw : a ≠ w)
    (hpar : ∀ W : Finset V,
      Even ((∑ v ∈ W, target a a' b b' v) + ((cutEdges G W ∩ H).card : ℤ)))
    (hl : Linked G H a b) (hfail : ¬ Fail1 G H e w a a' b b') :
    ∃ o : E → ℤ, (∀ g ∈ H, o g = 1 ∨ o g = -1) ∧ (∀ g, g ∉ H → o g = 0) ∧
      (∀ v, divergence G o v = target a a' b b' v) ∧ valueAt G o a e = 1 := by
  refine exists_orientation_one a a' b b' he hj haw hpar fun W hW hw ha' => ?_
  by_contra hcon
  push Not at hcon
  by_cases ha : a ∈ W
  · have hcl : Closed G H W := hW.of_erase ((hj.cross_iff W).mpr ⟨fun _ => hw, fun _ => ha⟩)
    exact hcon.1 ((hl W hcl).mp ha)
  · exact hfail ⟨W, hW, hw, ha', ha, hcon.1, hcon.2⟩

/-- Two demanded incidences, at the positive mark `a` and the negative mark `b`. Under the
parity hypothesis, for linked `a` and `b`, both can be met when neither fails alone and
they do not fail together. -/
theorem exists_orientation_demands (a a' b b' : V) {e f : E} {w x : V} (he : e ∈ H)
    (hf : f ∈ H) (hef : e ≠ f) (hje : Joins G e a w) (hjf : Joins G f b x) (haw : a ≠ w)
    (hbx : b ≠ x)
    (hpar : ∀ W : Finset V,
      Even ((∑ v ∈ W, target a a' b b' v) + ((cutEdges G W ∩ H).card : ℤ)))
    (hl : Linked G H a b) (h₁ : ¬ Fail1 G H e w a a' b b') (h₂ : ¬ Fail1 G H f x b b' a a')
    (h₃ : ¬ Cross2 G H e f a w a' b x b') :
    ∃ o : E → ℤ, (∀ g ∈ H, o g = 1 ∨ o g = -1) ∧ (∀ g, g ∉ H → o g = 0) ∧
      (∀ v, divergence G o v = target a a' b b' v) ∧ valueAt G o a e = 1 ∧
      valueAt G o b f = -1 := by
  refine exists_orientation_two a a' b b' he hf hef hje hjf haw hbx hpar
    fun W hW hw ha' => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨hx, hb'⟩ := hcon
  by_cases ha : a ∈ W <;> by_cases hb : b ∈ W
  · apply h₂
    have hW' : Closed G (H.erase f) W := by
      rw [Finset.erase_right_comm] at hW
      exact hW.of_erase ((hje.cross_iff W).mpr ⟨fun _ => hw, fun _ => ha⟩)
    exact ⟨Finset.univ \ W, hW'.compl, by simp [hx], by simp [hb'], by simp [hb], by simp [ha],
      by simp [ha']⟩
  · have hW' : Closed G (H.erase e) W :=
      hW.of_erase ((hjf.cross_iff W).mpr ⟨fun h => absurd h hb, fun h => absurd h hx⟩)
    have hcl : Closed G H W :=
      hW'.of_erase ((hje.cross_iff W).mpr ⟨fun _ => hw, fun _ => ha⟩)
    exact hb ((hl W hcl).mp ha)
  · apply h₃
    exact ⟨Finset.univ \ W, hW.compl, by simp [ha], by simp [hw], by simp [ha'], by simp [hb],
      by simp [hx], by simp [hb']⟩
  · apply h₁
    have hW' : Closed G (H.erase e) W :=
      hW.of_erase ((hjf.cross_iff W).mpr ⟨fun h => absurd h hb, fun h => absurd h hx⟩)
    exact ⟨W, hW', hw, ha', ha, hb, hb'⟩

/-- A pair of positive marks with one incidence each. Under the parity hypothesis, when
both are linked to the negative mark `b`, one of the two incidences can be made to leave
its mark. -/
theorem exists_orientation_pair (a a' b b' : V) {e e' : E} {w w' : V} (he : e ∈ H)
    (he' : e' ∈ H) (hj : Joins G e a w) (hj' : Joins G e' a' w') (haw : a ≠ w)
    (haw' : a' ≠ w')
    (hpar : ∀ W : Finset V,
      Even ((∑ v ∈ W, target a a' b b' v) + ((cutEdges G W ∩ H).card : ℤ)))
    (hl : Linked G H a b) (hl' : Linked G H a' b) :
    ∃ o : E → ℤ, (∀ g ∈ H, o g = 1 ∨ o g = -1) ∧ (∀ g, g ∉ H → o g = 0) ∧
      (∀ v, divergence G o v = target a a' b b' v) ∧
      (valueAt G o a e = 1 ∨ valueAt G o a' e' = 1) := by
  by_cases hF : Fail1 G H e w a a' b b'
  · have hF' : ¬ Fail1 G H e' w' a' a b b' := fun h => fail1_fail1 hj hj' hl hF h
    have hpar' : ∀ W : Finset V,
        Even ((∑ v ∈ W, target a' a b b' v) + ((cutEdges G W ∩ H).card : ℤ)) := by
      intro W
      rw [target_swap_pos]
      exact hpar W
    obtain ⟨o, hu, hz, hd, hv⟩ := exists_orientation_demand a' a b b' he' hj' haw' hpar' hl' hF'
    exact ⟨o, hu, hz, fun v => by rw [hd v, target_swap_pos], Or.inr hv⟩
  · obtain ⟨o, hu, hz, hd, hv⟩ := exists_orientation_demand a a' b b' he hj haw hpar hl hF
    exact ⟨o, hu, hz, hd, Or.inl hv⟩

/-- A demanded incidence at the positive mark `a` that does not fail alone, together
with a pair of negative marks with one incidence each. Under the parity hypothesis, when
`a` is linked to both negative marks, the demand is met and one of the two incidences
enters its mark. -/
theorem exists_orientation_demand_pair (a a' b b' : V) {e f f' : E} {w x x' : V}
    (he : e ∈ H) (hf : f ∈ H) (hf' : f' ∈ H) (hje : Joins G e a w) (hjf : Joins G f b x)
    (hjf' : Joins G f' b' x') (haw : a ≠ w) (hbx : b ≠ x) (hbx' : b' ≠ x') (hef : e ≠ f)
    (hef' : e ≠ f')
    (hpar : ∀ W : Finset V,
      Even ((∑ v ∈ W, target a a' b b' v) + ((cutEdges G W ∩ H).card : ℤ)))
    (hl : Linked G H a b) (hl' : Linked G H a b') (hfail : ¬ Fail1 G H e w a a' b b') :
    ∃ o : E → ℤ, (∀ g ∈ H, o g = 1 ∨ o g = -1) ∧ (∀ g, g ∉ H → o g = 0) ∧
      (∀ v, divergence G o v = target a a' b b' v) ∧ valueAt G o a e = 1 ∧
      (valueAt G o b f = -1 ∨ valueAt G o b' f' = -1) := by
  by_contra hno
  have k₁ : Fail1 G H f x b b' a a' ∨ Cross2 G H e f a w a' b x b' := by
    by_contra h
    push Not at h
    obtain ⟨o, hu, hz, hd, hv, hv'⟩ :=
      exists_orientation_demands a a' b b' he hf hef hje hjf haw hbx hpar hl hfail h.1 h.2
    exact hno ⟨o, hu, hz, hd, hv, Or.inl hv'⟩
  have k₂ : Fail1 G H f' x' b' b a a' ∨ Cross2 G H e f' a w a' b' x' b := by
    by_contra h
    push Not at h
    have hpar' : ∀ W : Finset V,
        Even ((∑ v ∈ W, target a a' b' b v) + ((cutEdges G W ∩ H).card : ℤ)) := by
      intro W
      rw [← target_swap_neg]
      exact hpar W
    obtain ⟨o, hu, hz, hd, hv, hv'⟩ :=
      exists_orientation_demands a a' b' b he hf' hef' hje hjf' haw hbx' hpar' hl'
        (fun h' => hfail h'.swap) h.1 h.2
    exact hno ⟨o, hu, hz, fun v => by rw [hd v, ← target_swap_neg], hv, Or.inr hv'⟩
  rcases k₁ with hFf | hC
  · rcases k₂ with hFf' | hC'
    · exact fail1_fail1 hjf hjf' hl.symm hFf hFf'
    · exact hfail (fail1_cross2 hjf hjf' hje he hef hFf hC'.symm)
  · rcases k₂ with hFf' | hC'
    · exact hfail (fail1_cross2 hjf' hjf hje he hef' hFf' hC.symm).swap
    · exact hfail (cross2_cross2 hjf hjf' hC hC')

/-- Both pairs carry one incidence at each mark. Under the parity hypothesis, when each
positive mark is linked to each negative mark, an orientation can be chosen so that one
incidence leaves a positive mark and one incidence enters a negative mark. -/
theorem exists_orientation_pairs (a a' b b' : V) {e e' f f' : E} {w w' x x' : V}
    (he : e ∈ H) (he' : e' ∈ H) (hf : f ∈ H) (hf' : f' ∈ H) (hje : Joins G e a w)
    (hje' : Joins G e' a' w') (hjf : Joins G f b x) (hjf' : Joins G f' b' x') (haw : a ≠ w)
    (haw' : a' ≠ w') (hbx : b ≠ x) (hbx' : b' ≠ x') (hef : e ≠ f) (hef' : e ≠ f')
    (he'f : e' ≠ f) (he'f' : e' ≠ f')
    (hpar : ∀ W : Finset V,
      Even ((∑ v ∈ W, target a a' b b' v) + ((cutEdges G W ∩ H).card : ℤ)))
    (hab : Linked G H a b) (hab' : Linked G H a b') (ha'b : Linked G H a' b)
    (ha'b' : Linked G H a' b') :
    ∃ o : E → ℤ, (∀ g ∈ H, o g = 1 ∨ o g = -1) ∧ (∀ g, g ∉ H → o g = 0) ∧
      (∀ v, divergence G o v = target a a' b b' v) ∧
      (valueAt G o a e = 1 ∨ valueAt G o a' e' = 1) ∧
      (valueAt G o b f = -1 ∨ valueAt G o b' f' = -1) := by
  by_cases hF : Fail1 G H e w a a' b b'
  · have hF' : ¬ Fail1 G H e' w' a' a b b' := fun h => fail1_fail1 hje hje' hab hF h
    have hpar' : ∀ W : Finset V,
        Even ((∑ v ∈ W, target a' a b b' v) + ((cutEdges G W ∩ H).card : ℤ)) := by
      intro W
      rw [target_swap_pos]
      exact hpar W
    obtain ⟨o, hu, hz, hd, hv, hv'⟩ :=
      exists_orientation_demand_pair a' a b b' he' hf hf' hje' hjf hjf' haw' hbx hbx' he'f
        he'f' hpar' ha'b ha'b' hF'
    exact ⟨o, hu, hz, fun v => by rw [hd v, target_swap_pos], Or.inr hv, hv'⟩
  · obtain ⟨o, hu, hz, hd, hv, hv'⟩ :=
      exists_orientation_demand_pair a a' b b' he hf hf' hje hjf hjf' haw hbx hbx' hef hef'
        hpar hab hab' hF
    exact ⟨o, hu, hz, hd, Or.inl hv, hv'⟩

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
