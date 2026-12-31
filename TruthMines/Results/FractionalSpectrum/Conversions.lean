module

public import TruthMines.Results.FractionalSpectrum.Stars
public import TruthMines.Core.Combinatorics.GraphSpectrum.GraphPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ordered word conversions, viewed through the preimages of
independent sets. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.Combinatorics.Pentagon
namespace TruthMines.Results.FractionalSpectrum

open TruthMines.Core.Combinatorics.GraphSpectrum

abbrev Input (d a n : ℕ) := Fin a × Word (X d) n
abbrev Output (d b n : ℕ) := Fin b × Word (Y d) n

variable {d n a b : ℕ}

def outer (x : Input d a n) : Word Site n := fun i => (x.2 i).1
def inner (x : Input d a n) : Word (Pair d) n := fun i => (x.2 i).2

def matchX (x y : X d) := (x.1 = y.1 ∧ Meet x.2 y.2) ∨ Near x.1 y.1
def matchY (x y : Y d) := x = y ∨ Near x.1 y.1

def Compatible (x y : Output d b n) := x.1 = y.1 ∧ ∀ i, matchY (x.2 i) (y.2 i)
def Reflects (f : Input d a n → Output d b n) :=
  ∀ x y, Compatible (f x) (f y) → x.1 = y.1 ∧ ∀ i, matchX (x.2 i) (y.2 i)

theorem Compatible.self (x : Output d b n) : Compatible x x :=
  ⟨rfl, fun _ => Or.inl rfl⟩

theorem Reflects.same {f : Input d a n → Output d b n} (hf : Reflects f)
    {x y : Input d a n} (h : Compatible (f x) (f y)) {i : Fin n} (he : outer x i = outer y i) :
    Meet (inner x i) (inner y i) := by
  rcases (hf x y h).2 i with hh|hh
  · exact hh.2
  · exact (near_ne _ _ hh he).elim

theorem reflects_of_maps (h :
    ((Graph.clique a).prod ((source d).power n)).Maps
      ((Graph.clique b).prod ((target d).power n))) :
    ∃ f : Input d a n → Output d b n, Reflects f := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f, fun x y h => ?_⟩
  have hn : ¬((Graph.clique a).prod ((source d).power n)).D.Adj x y := by
    intro e
    rcases hf e with e'|⟨i,e'⟩
    · exact e' h.1
    rcases h.2 i with he|he
    · exact e'.ne he
    rcases e' with he'|he'
    · exact he'.2 he
    · exact near_ne _ _ he he'.1
  refine ⟨by_contra fun t => hn (.inl t), fun i => ?_⟩
  by_cases hn' : Near (x.2 i).1 (y.2 i).1
  · exact .inr hn'
  have he : (x.2 i).1 = (y.2 i).1 := by
    by_contra ht
    exact hn (.inr ⟨i,.inl ⟨ht,hn'⟩⟩)
  refine .inl ⟨he,?_⟩
  by_contra ht
  exact hn (.inr ⟨i,.inr ⟨he,ht⟩⟩)

theorem independent_size (hd : 3 ≤ d) {s : Finset (X d)}
    (hi : ∀ x ∈ s, ∀ y ∈ s, matchX x y) : #s ≤ 2 * width d := by
  have outer_near : ∀ i ∈ s.image Prod.fst, ∀ j ∈ s.image Prod.fst, i ≠ j → Near i j := by
    intro i hi' j hj' ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj'
    exact (hi x hx y hy).resolve_left fun e => ne e.1
  have hcard : #(s.image Prod.fst) ≤ 2 := by
    by_contra! h
    obtain ⟨i,hi',j,hj',k,hk',ij,ik,jk⟩ := two_lt_card.mp h
    exact no_triangle i j k (outer_near i hi' j hj' ij) (outer_near j hj' k hk' jk)
      (outer_near k hk' i hi' ik.symm)
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := s) (t := s.image Prod.fst)
    (fun _ hx => mem_image_of_mem _ hx)]
  refine le_trans (sum_le_card_nsmul _ _ (width d) ?_) ?_
  · intro i _
    let t := s.filter (fun x => x.1 = i)
    have inj : Set.InjOn (@Prod.snd Site (Pair d)) (↑t : Set (X d)) := by
      intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    change #t ≤ _
    rw [← card_image_of_injOn inj]
    apply intersect_size hd
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    exact ((hi x hx y hy).resolve_right (fun h => near_ne _ _ h (ex.trans ey.symm))).2
  · simpa only [smul_eq_mul] using Nat.mul_le_mul_right (width d) hcard

theorem size_product {I J : Type} [DecidableEq J] {s : Finset I} {f : I → Word J n}
    (hinj : Set.InjOn f ↑s) :
    #s ≤ ∏ i, #(s.image fun x => f x i) := by
  rw [← Fintype.card_piFinset (α := fun _ => J) (fun i => s.image fun x => f x i)]
  apply card_le_card_of_injOn f _ hinj
  exact fun _ hx => Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hx

theorem preimage_bound (hd : 3 ≤ d) {f : Input d a n → Output d b n} (hf : Reflects f)
    {s : Finset (Input d a n)} (hs : ∀ x ∈ s, ∀ y ∈ s, Compatible (f x) (f y)) :
    #s ≤ (2 * width d)^n := by
  have h := fun x hx y hy => hf x y (hs x hx y hy)
  have hinj : Set.InjOn (@Prod.snd (Fin a) (Word (X d) n)) (↑s : Set (Input d a n)) := by
    intro x hx y hy he
    exact Prod.ext (h x hx y hy).1 he
  refine (size_product hinj).trans ?_
  suffices (∏ i : Fin n, #(s.image fun x => x.2 i)) ≤ ∏ _i : Fin n, (2 * width d) by
    simpa using this
  apply prod_le_prod
  intro i _
  apply independent_size hd
  intro p hp q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  exact (h x hx y hy).2 i

theorem card_word (I : Type) [Fintype I] (n : ℕ) :
    Fintype.card (Word I n) = Fintype.card I ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]

theorem card_input (d a n : ℕ) :
    Fintype.card (Input d a n) = a * (5*d*width d)^n := by
  rw [Fintype.card_prod,card_word,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,
    card_pair_width, mul_assoc 5]

end TruthMines.Results.FractionalSpectrum
