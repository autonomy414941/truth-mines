module

public import TruthMines.Results.TuranSlice.Recovery

@[expose] public section

noncomputable section

namespace TruthMines.Results.TuranSlice

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [LinearOrder V] {G : SimpleGraph V} {L S B D : Finset V}
  {g : V → V} {a b r t z c : ℕ}

lemma split_filter (S : Finset V) (g : V → V) (D : Finset V) :
    (S.filter (fun v => g v ∈ D)).card = ∑ i ∈ D, (cell S g i).card := by
  rw [← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro i _
  apply congrArg Finset.card
  ext v
  simp only [mem_filter, in_cell]

lemma class_charge (a : ℕ) (sub : D ⊆ L.image g) :
    2 * (D.card * a) ≤ (∑ i ∈ L.image g, pen a (cell L g i).card) +
      2 * (L.filter (fun v => g v ∈ D)).card := by
  have h := sum_le_sum (s := D) (fun i _ => pen_covers a (cell L g i).card)
  have p := sum_le_sum_of_subset (f := fun i => pen a (cell L g i).card) sub
  rw [sum_add_distrib, ← mul_sum, sum_const_nat (fun _ _ => rfl)] at h
  rw [split_filter, mul_sum]
  nlinarith

omit [LinearOrder V] in
lemma clean_cost (ind : ∀ u ∈ L, ∀ v ∈ L, g u = g v → ¬G.Adj u v) :
    inside G L g = 0 := by
  rw [inside_sum]
  apply sum_eq_zero
  intro u hu
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hv, e, a⟩ := mem_filter.mp hv
  exact ind u hu v hv e a

omit [LinearOrder V] in
lemma miss_self (G : SimpleGraph V) (B : Finset V) : B.card ≤ absent G B B := by
  rw [absent_sum]
  calc
    _ = ∑ _v ∈ B, 1 := by simp
    _ ≤ _ := sum_le_sum (fun v hv =>
      card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,G.loopless.irrefl _⟩⟩)

lemma missing_support [Fintype V] (G : SimpleGraph V) (S L : Finset V) (g : V → V) (D : Finset V) :
    (L.filter (fun v => g v ∈ D)).card ≤ absent G S L +
      ((common G S L).filter (fun v => g v ∈ D)).card := by
  let P := fun v => g v ∈ D
  let A := fun v => ∀ u ∈ S, G.Adj u v
  rw [absent_symm, absent_sum]
  change (L.filter P).card ≤ _ + ((L.filter A).filter P).card
  rw [filter_filter, card_filter P, card_filter (fun v => A v ∧ P v), ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases m : P v
  · by_cases ok : A v
    · simp [m,ok]
    · unfold A at ok
      push Not at ok
      obtain ⟨u, hu, no⟩ := ok
      have ge : 0 < (S.filter (fun w => ¬G.Adj v w)).card :=
        card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, fun adj => no adj.symm⟩⟩
      rw [ite_eq_left m]
      omega
  · simp [m]

variable [Fintype V]

lemma missing_outside (h : Usable G a t z c b) (v : V) (hv : v ∈ high G a b) :
    a ≤ ((low G a b).filter (fun w => ¬ G.Adj v w)).card := by
  have sub : closed G v ⊆ ((low G a b).filter (fun w => ¬ G.Adj v w)) ∪ high G a b := by
    intro w hw
    by_cases u : w ∈ low G a b
    · exact mem_union_left _ (mem_filter.mpr ⟨u,in_closed.mp hw⟩)
    · exact mem_union_right _ (in_high.mpr (lt_of_not_ge (fun l => u (in_low.mpr l))))
  have le := (card_le_card sub).trans (card_union_le _ _)
  have large := in_high.mp hv
  have cap := h.1
  omega

lemma combined_absent (h : Usable G a t z c b) (sub : S ⊆ high G a b)
    (g : V → V) (D : Finset V) :
    let L := low G a b
    let B := high G a b
    B.card*a + (L.filter (fun v => g v ∈ D)).card ≤
      absent G B L + S.card*a + ((common G S L).filter (fun v => g v ∈ D)).card := by
  intro L B
  have pieces : absent G B L = absent G (B \ S) L + absent G S L := by
    have q := mass_union (U := L) (fun x y => ¬ G.Adj x y)
      (show Disjoint (B \ S) S from sdiff_disjoint)
    rw [sdiff_union_of_subset (show S ⊆ B from sub)] at q
    exact q
  have quota : (B \ S).card * a ≤ absent G (B \ S) L := by
    rw [absent_sum, ← sum_const_nat (s := B \ S) (f := fun _ => a) (fun _ _ => rfl)]
    exact sum_le_sum (fun v hv => missing_outside h v (mem_sdiff.mp hv).1)
  have eq : (B \ S).card * a + S.card * a = B.card * a := by
    rw [← add_mul, card_sdiff_add_card_eq_card sub]
  have uq := missing_support G S L g D
  omega

lemma deficit (layer : Layer G r a t) (h : Usable G a t z c b)
    (core : Core G (low G a b) g r b t) (sub : S ⊆ high G a b) :
    let L := low G a b
    let D := poor G S L g (richCut c b)
    let U := pool G S L g (richCut c b)
    across G L g + 2 * (D.card * a) ≤ 2 * (t + S.card * a + U.card) := by
  intro L D U
  let B := high G a b
  have full : L ∪ B = (univ : Finset V) := reunite
  have n : L.card + B.card = Fintype.card V := by
    rw [← card_union_of_disjoint (show Disjoint L B from low_high),
      full, card_univ]
  have pairs : absent G univ univ =
      absent G B B + 2 * absent G B L + absent G L L := by
    have eq := absent_split G (show Disjoint L B from low_high).symm
    rw [union_comm, full] at eq
    exact eq
  have eq := exact_budget (S := L) (f := g) (J := L.image g)
    (fun _ hv => mem_image_of_mem _ hv) G a
  have count : (L.image g).card = r := core.count
  have free : inside G L g = 0 := clean_cost core.clean
  rw [count, free, add_zero] at eq
  have charge := class_charge a (show D ⊆ L.image g from filter_subset _ _)
  have cross := combined_absent h sub g D
  change B.card*a + (L.filter (fun v => g v ∈ D)).card ≤
    absent G B L + S.card*a + U.card at cross
  unfold Layer at layer
  rw [← n, pairs] at layer
  nlinarith only [eq, charge, cross, layer, miss_self G B]

lemma pool_small (G : SimpleGraph V) (S L : Finset V) (g : V → V) (q : ℕ) :
    (pool G S L g q).card ≤ (poor G S L g q).card * q := by
  unfold pool
  rw [split_filter, ← sum_const_nat (s := poor G S L g q) (f := fun _ => q) (fun _ _ => rfl)]
  exact sum_le_sum (fun _ hi => Nat.le_of_lt (mem_filter.mp hi).2)

lemma num_poor (h : Usable G a t z c b) (layer : Layer G r a t)
    (core : Core G (low G a b) g r b t) (sub : S ⊆ high G a b)
    (_pos : 0 < c) :
    (poor G S (low G a b) g (richCut c b)).card < S.card + c := by
  let q := richCut c b
  let D := (poor G S (low G a b) g q).card
  have sl : t + ((high G a b).card + c)*q < c*a := h.2.2
  have lim : q < a := by
    by_contra! bad
    have ge := Nat.mul_le_mul (Nat.le_add_left c (high G a b).card) bad
    omega
  have left : D*a ≤ t + S.card*a + D*q := by
    have hi := pool_small G S (low G a b) g q
    have lo := deficit layer h core sub
    dsimp only at lo
    change across G (low G a b) g + 2*(D*a) ≤
      2*(t + S.card*a + (pool G S (low G a b) g q).card) at lo
    change (pool G S (low G a b) g q).card ≤ D * q at hi
    omega
  change D < _
  by_contra! ge
  have use := Nat.mul_le_mul_right (a - q) ge
  have rl : (S.card+c)*(a-q)+(S.card+c)*q = (S.card+c)*a := by
    rw [← mul_add, Nat.sub_add_cancel lim.le]
  have rr : D*(a-q)+D*q = D*a := by rw [← mul_add, Nat.sub_add_cancel lim.le]
  have le := Nat.mul_le_mul_right q (card_le_card sub)
  nlinarith only [left, sl, use, rl, rr, le]

end TruthMines.Results.TuranSlice
