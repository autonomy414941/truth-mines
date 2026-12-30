module

public import TruthMines.Results.RegularClique.Positions

@[expose] public section

noncomputable section

namespace TruthMines.Results.RegularClique

open SimpleGraph Finset
open scoped Classical

abbrev Seat (a b p h : ℕ) :=
  (Bool × Fin a × Fin p) ⊕ (Fin h × Fin b × Bool)

variable {a b p h : ℕ}

def agree (x : Table a b p h) (r : Bool × Fin a × Fin p)
    (c : Fin h × Fin b × Bool) : Prop :=
  x (r.2.1, c.2.1, r.2.2, c.1) = c.2.2

def seatRel (x : Table a b p h) : Seat a b p h → Seat a b p h → Prop
  | .inl u, .inl v => u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2
  | .inr u, .inr v => u.1 ≠ v.1 ∧ u.2.1 = v.2.1
  | .inl u, .inr v => agree x u v
  | .inr v, .inl u => agree x u v

def rectangle (x : Table a b p h) : SimpleGraph (Seat a b p h) where
  Adj := seatRel x
  symm := by
    constructor
    rintro (u|u) (v|v) e
    · exact ⟨Ne.symm e.1, Eq.symm e.2.1, Ne.symm e.2.2⟩
    · exact e
    · exact e
    · exact ⟨Ne.symm e.1, Eq.symm e.2⟩
  loopless := by
    constructor
    rintro (u|u) e <;> exact e.1 rfl

lemma bits_nonempty (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hh : 0 < h) :
    (bits a b p h).Nonempty :=
  ⟨_, ⟨(⟨0, ha⟩, ⟨0, hb⟩, ⟨0, hp⟩, ⟨0, hh⟩), rfl⟩⟩

lemma signed_agree (r : Bool × Fin a × Fin p) (c : Fin h × Fin b × Bool) :
    Literal (bits a b p h) (fun x => agree x r c) := by
  let i : Addr a b p h := (r.2.1, c.2.1, r.2.2, c.1)
  exact ⟨_, ⟨i, rfl⟩, fun z => decide (z = c.2.2), fun x => decide_eq_true_iff⟩

lemma signed_rect (hi : (bits a b p h).Nonempty) : Signed (bits a b p h) rectangle := by
  rintro (u|u) (v|v)
  · exact Literal.fixed hi (u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)
  · exact signed_agree u v
  · exact signed_agree v u
  · exact Literal.fixed hi (u.1 ≠ v.1 ∧ u.2.1 = v.2.1)

def seatColor : Seat a b p h → Bool ⊕ Fin h
  | .inl r => .inl r.1
  | .inr c => .inr c.1

lemma colors {x : Table a b p h} {u v : Seat a b p h} (e : (rectangle x).Adj u v) :
    seatColor u ≠ seatColor v := by
  rcases u with u|u <;> rcases v with v|v <;> simp only [seatColor]
  · exact fun t => e.1 (Sum.inl.inj t)
  · exact fun t => by cases t
  · exact fun t => by cases t
  · exact fun t => e.1 (Sum.inr.inj t)

lemma all_colors {x : Table a b p h} (bad : ¬(rectangle x).CliqueFree (h + 2)) :
    ∃ g : Bool ⊕ Fin h → Seat a b p h, Along (rectangle x) g ∧
      ∀ i, seatColor (g i) = i := by
  obtain ⟨f, hf⟩ := along_of_not_free bad
  let c := seatColor ∘ f
  have inj : Function.Injective c := by
    intro i j eq
    by_contra ne
    exact colors (hf i j ne) eq
  let e := Equiv.ofBijective c
    ((Fintype.bijective_iff_injective_and_card c).mpr ⟨inj, by simp [add_comm]⟩)
  exact ⟨f ∘ e.symm, fun _ _ ne => hf _ _ (e.symm.injective.ne ne), e.apply_symm_apply⟩

lemma collide {x : Table a b p h} (hh : 0 < h)
    (bad : ¬(rectangle x).CliqueFree (h + 2)) : ¬Fresh x := by
  obtain ⟨g, hg, hc⟩ := all_colors bad
  have row : ∀ d : Bool, ∃ i u, g (.inl d) = .inl (d, i, u) := by
    intro d
    have t := hc (.inl d)
    rcases eq : g (.inl d) with ⟨e,i,u⟩ | v
    · rw [eq] at t
      exact ⟨i, u, by rw [show e = d from Sum.inl.inj t]⟩
    · rw [eq] at t
      cases t
  have col : ∀ e : Fin h, ∃ j z, g (.inr e) = .inr (e, j, z) := by
    intro e
    have t := hc (.inr e)
    rcases eq : g (.inr e) with v | ⟨d,j,z⟩
    · rw [eq] at t
      cases t
    · rw [eq] at t
      exact ⟨j, z, by rw [show d = e from Sum.inr.inj t]⟩
  obtain ⟨i,u,hu⟩ := row false
  obtain ⟨i',v,hv⟩ := row true
  choose j z hz using col
  have aij := hg (.inl false) (.inl true) (by simp)
  rw [hu, hv] at aij
  have ie : i = i' := aij.2.1
  subst i'
  let e₀ : Fin h := ⟨0, hh⟩
  have same : ∀ e, j e = j e₀ := by
    intro e
    by_cases eq : e = e₀
    · exact congrArg j eq
    have t := hg (.inr e) (.inr e₀) (fun p => eq (Sum.inr.inj p))
    rw [hz e, hz e₀] at t
    exact t.2
  intro fresh
  apply (show u ≠ v from aij.2.2)
  apply fresh i (j e₀)
  funext e
  have p := hg (.inl false) (.inr e) (by simp)
  have q := hg (.inl true) (.inr e) (by simp)
  rw [hu, hz e, same e] at p
  rw [hv, hz e, same e] at q
  exact (show x (i, j e₀, u, e) = z e from p).trans
    (show x (i, j e₀, v, e) = z e from q).symm

lemma rect_free (x : Table a b p h) (hh : 0 < h) :
    (rectangle x).CliqueFree (h + 2) ↔ Fresh x := by
  constructor
  · intro free i j u v eq
    by_contra ne
    let g : Bool ⊕ Fin h → Seat a b p h := Sum.elim
      (fun d => .inl (d, i, if d then v else u))
      (fun e => .inr (e, j, x (i, j, u, e)))
    have along : Along (rectangle x) g := by
      rintro (c|c) (d|d) diff
      · cases c <;> cases d
        · exact (diff rfl).elim
        · exact ⟨by simp, rfl, ne⟩
        · exact ⟨by simp, rfl, Ne.symm ne⟩
        · exact (diff rfl).elim
      · cases c
        · rfl
        · exact (congrFun eq d).symm
      · cases d
        · rfl
        · exact (congrFun eq c).symm
      · exact ⟨fun e => diff (congrArg Sum.inr e), rfl⟩
    exact along.large (by simp [add_comm]) free
  · exact fun fresh => by_contra fun bad => collide hh bad fresh

end TruthMines.Results.RegularClique
