module

public import TruthMines.Results.EDSAbelianUnits.ChartCycle
public import TruthMines.Results.EDSAbelianUnits.CycleCut

/-! A nonconstant connected factor is either a one-name clique
or a colored simple cycle. The cycle's cut components are its marks. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.FactorShape

open TruthMines.Results.EDSAbelianUnits.ChartProduct
open TruthMines.Results.EDSAbelianUnits.ChartCycle
open TruthMines.Results.EDSAbelianUnits.FibreAction
open TruthMines.Results.EDSAbelianUnits.Support
open Function

variable {G P I V : Type*} [CommGroup G] [AddCommGroup V] [Fintype P]
variable (M : CoordinateAction G P I V)

structure Cycle where
  succ : Equiv.Perm P
  reaches : ∀ x y : P, ∃ n : ℕ, succ^[n] x = y
  adj : ∀ x y, Adj M x y ↔ y = succ x ∨ y = succ.symm x
  four : 4 ≤ Fintype.card P

omit [AddCommGroup V] in
theorem nonloop_edge [Nontrivial P] (p : P)
    (hC : ∀ x, Relation.ReflTransGen (Edge M) p x) : ∃ x y, Adj M x y := by
  classical
  by_contra h
  obtain ⟨q,hq⟩ := exists_ne p
  have hx := hC q
  apply hq
  induction hx with
  | refl => rfl
  | @tail u v _ he ih =>
    have hEq : u = v := Classical.byContradiction (fun hn => h ⟨u,v,hn,he⟩)
    exact hEq.symm.trans (ih (fun hu => hq (hEq.symm.trans hu)))

theorem clique_or_cycle [Nontrivial P] [Nonempty I] (hR : Function.Injective M.read)
    (p : P) (hC : ∀ x, Relation.ReflTransGen (Edge M) p x)
    (hP : ∀ x y : P, ∃ g, M.point g x = y) (hI : ∀ i j : I, ∃ g, M.slot g i = j) :
    Subsingleton I ∨ Nonempty (Cycle M) := by
  classical
  rcases subsingleton_or_nontrivial I with h | h
  · exact Or.inl h
  · obtain ⟨i,j,hij⟩ := exists_pair_ne I
    obtain ⟨g,hg⟩ := hI i j
    have hm : ∃ g : G, ∃ i : I, M.slot g i ≠ i := ⟨g,i,fun he => hij (he.symm.trans hg)⟩
    obtain ⟨a,ha,hBase⟩ := two_neighbours M hR (nonloop_edge M p hC) hm hP hI p hC
    have hN := neighbours_transport M hP p a hBase
    refine Or.inr ⟨⟨M.point a,successor_reaches M p a hC hN,fun x y => ?_,card_four M hR a ha p hN⟩⟩
    change Adj M x y ↔ y = M.point a x ∨ y = (M.point a)⁻¹ x
    simpa only [map_inv] using hN x y

noncomputable def edgeColour (hR : Function.Injective M.read) (C : Cycle M) (x : P) : I :=
  Classical.choose (adj_has_support M hR ((C.adj x (C.succ x)).2 (Or.inl rfl)))

theorem edgeColour_spec (hR : Function.Injective M.read) (C : Cycle M) (x : P) :
    At (diff M x (C.succ x)) (edgeColour M hR C x) :=
  Classical.choose_spec (adj_has_support M hR ((C.adj x (C.succ x)).2 (Or.inl rfl)))

def Avoid (j : I) (x y : P) : Prop :=
  ∃ i, i ≠ j ∧ ∀ k, k ≠ i → M.read x k = M.read y k

omit [Fintype P] in
theorem avoid_nonloop_support {j : I} {x y : P} (hR : Function.Injective M.read)
    (hxy : x ≠ y) (h : Avoid M j x y) : ∃ i, i ≠ j ∧ At (diff M x y) i := by
  obtain ⟨i,hi,hEdge⟩ := h
  refine ⟨i,hi,fun he => hxy (hR (funext fun k => ?_)),fun k hk => sub_eq_zero.mpr (hEdge k hk)⟩
  classical
  by_cases hki : k = i
  · subst k
    exact sub_eq_zero.mp he
  · exact hEdge k hki

theorem avoids_iff_cycle_cut (hR : Function.Injective M.read) (C : Cycle M) (j : I) (x y : P) :
    Relation.ReflTransGen (Avoid M j) x y ↔
      (CycleCut.cutSetoid C.succ (edgeColour M hR C) j).r x y := by
  classical
  constructor
  · intro hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ he ih =>
      by_cases huv : u = v
      · simpa only [huv] using ih
      · obtain ⟨i,hi,hs⟩ := avoid_nonloop_support M hR huv he
        rcases (C.adj u v).1 (support_gives_adj M hs) with h | h
        · subst v
          have hh := at_ne hs (edgeColour_spec M hR C u).1
          exact ih.tail (Or.inl ⟨rfl, hh.symm ▸ hi⟩)
        · have hvu : u = C.succ v := by rw [h,C.succ.apply_symm_apply]
          have hCol := support_reverse M (edgeColour_spec M hR C v)
          rw [← hvu] at hCol
          have hh := at_ne hs hCol.1
          exact ih.tail (Or.inr ⟨hvu, hh.symm ▸ hi⟩)
  · intro hp
    change Relation.ReflTransGen _ x y at hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ he ih =>
      rcases he with ⟨rfl,hi⟩ | ⟨h,hi⟩
      · apply ih.tail
        refine ⟨edgeColour M hR C u,hi,fun k hk => ?_⟩
        exact sub_eq_zero.mp ((edgeColour_spec M hR C u).2 k hk)
      · apply ih.tail
        refine ⟨edgeColour M hR C v,hi,fun k hk => ?_⟩
        rw [h]
        exact (sub_eq_zero.mp ((edgeColour_spec M hR C v).2 k hk)).symm

theorem active_iff_mark (hR : Function.Injective M.read) (C : Cycle M)
    (p : P) (hC : ∀ x, Relation.ReflTransGen (Edge M) p x) (j : I) :
    (∃ x y, M.read x j ≠ M.read y j) ↔ ∃ x, edgeColour M hR C x = j := by
  classical
  constructor
  · intro h
    by_contra H
    have eqAt (y : P) : M.read p j = M.read y j := by
      have hp := hC y
      induction hp with
      | refl => rfl
      | @tail u v _ he ih =>
        by_cases hh : u = v
        · simpa only [hh] using ih
        · apply ih.trans
          rcases (C.adj u v).1 ⟨hh,he⟩ with h | h
          · subst v
            exact sub_eq_zero.mp ((edgeColour_spec M hR C u).2 _ (fun hj => H ⟨u,hj.symm⟩))
          · have hvu : u = C.succ v := by rw [h,C.succ.apply_symm_apply]
            rw [hvu]
            exact (sub_eq_zero.mp ((edgeColour_spec M hR C v).2 _ (fun hj => H ⟨v,hj.symm⟩))).symm
    obtain ⟨x,y,hxy⟩ := h
    exact hxy ((eqAt x).symm.trans (eqAt y))
  · rintro ⟨x,hx⟩
    refine ⟨x,C.succ x,fun he => (edgeColour_spec M hR C x).1 ?_⟩
    rw [hx]
    exact sub_eq_zero.mpr he

end TruthMines.Results.EDSAbelianUnits.FactorShape

namespace TruthMines.Results.EDSAbelianUnits.FactorShape

open TruthMines.Results.EDSAbelianUnits.ChartProduct
open TruthMines.Results.EDSAbelianUnits.ChartCycle

variable {G P I V : Type*} [CommGroup G] [AddCommGroup V] [Fintype P]
variable (M : CoordinateAction G P I V)

inductive Shape where
  | clique : Subsingleton I → Shape
  | cycle : Cycle M → Shape

def Shape.cost : Shape M → ℕ
  | .clique _ => 1
  | .cycle _ => 2

omit [AddCommGroup V] in
theorem Shape.cost_cases (S : Shape M) : S.cost = 1 ∨ S.cost = 2 := by
  cases S <;> simp [Shape.cost]

omit [AddCommGroup V] in
theorem Shape.min_size [Nontrivial P] (S : Shape M) :
    2^S.cost ≤ Fintype.card P := by
  cases S with
  | clique =>
    simpa [Shape.cost] using Nat.succ_le_of_lt (Fintype.one_lt_card (α:=P))
  | cycle C => simpa [Shape.cost] using C.four

variable [DecidableEq I] (S : Shape M) (hR : Function.Injective M.read)
  (p : P) (hC : ∀ x, Relation.ReflTransGen (Edge M) p x)

noncomputable def cutIndex (j : I) (hA : ∃ x y, M.read x j ≠ M.read y j) (x : P) : P :=
  match S with
  | .clique _ => x
  | .cycle C => CycleCut.endAt C.succ (edgeColour M hR C) j C.reaches
      ((active_iff_mark M hR C p hC j).1 hA) x

theorem cutIndex_eq_iff (j : I) (hA : ∃ u v, M.read u j ≠ M.read v j) (x y : P) :
    cutIndex M S hR p hC j hA x = cutIndex M S hR p hC j hA y ↔
      Relation.ReflTransGen (Avoid M j) x y := by
  cases S with
  | clique hS =>
    change x = y ↔ _
    constructor
    · intro h
      subst y
      exact Relation.ReflTransGen.refl
    · intro h
      induction h with
      | refl => rfl
      | tail _ he _ => obtain ⟨i,hi,_⟩ := he; exact (hi (hS.elim i j)).elim
  | cycle C =>
    rw [avoids_iff_cycle_cut M hR C]
    let hM := (active_iff_mark M hR C p hC j).1 hA
    change CycleCut.endAt C.succ (edgeColour M hR C) j C.reaches hM x =
      CycleCut.endAt C.succ (edgeColour M hR C) j C.reaches hM y ↔ _
    constructor
    · intro he
      let equiv := CycleCut.quotientEquivMarks C.succ (edgeColour M hR C) j C.reaches hM
      have he' : equiv (Quotient.mk _ x) = equiv (Quotient.mk _ y) := Subtype.ext he
      exact Quotient.exact (equiv.injective he')
    · exact CycleCut.end_constant C.succ (edgeColour M hR C) j C.reaches hM

theorem cutIndex_same_colour {i j : I}
    (hI : ∃ u v, M.read u i ≠ M.read v i)
    (hJ : ∃ u v, M.read u j ≠ M.read v j) {x y : P}
    (h : cutIndex M S hR p hC i hI x = cutIndex M S hR p hC j hJ y) : i = j := by
  cases S with
  | clique hc => exact hc.elim i j
  | cycle C =>
    exact (CycleCut.next_mark C.succ (edgeColour M hR C) i C.reaches
      ((active_iff_mark M hR C p hC i).1 hI) x).symm.trans
      ((congrArg (edgeColour M hR C) h).trans
        (CycleCut.next_mark C.succ (edgeColour M hR C) j C.reaches
          ((active_iff_mark M hR C p hC j).1 hJ) y))

end TruthMines.Results.EDSAbelianUnits.FactorShape
