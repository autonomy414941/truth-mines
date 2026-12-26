module

public import Mathlib.Basic.Finite.Sum
public import TruthMines.Results.IntersectionEmbedding.Boxes

/-!
# A tripartite Ramsey family with small intersections

Start with disjoint boxes labeled by all placements into a large template.
For each template triple, glue copies along its three vertex classes and
stabilize the coloring there. Across distinct copies only one label in each
part is shared. Each original box uses that label at most once.
-/

@[expose] public section

namespace TruthMines.Results.IntersectionEmbedding

open Function Finset

namespace Partite

variable {A P I V W : Type}

def Separated (f : I → Box A (P × V)) : Prop :=
  ∀ i t, Injective fun x => (f i t x).1

def Controls (f : I → Box A (P × V)) (L : Finset (P × P × P)) : Prop :=
  ∀ c : Coloring (P × V), ∃ d : Coloring P, ∀ b : Box A P,
    ∃ i : I, (∀ t x, (f i t x).1 = b t x) ∧
      ∀ x y z, (b 0 x, b 1 y, b 2 z) ∈ L →
        c (f i 0 x) (f i 1 y) (f i 2 z) = d (b 0 x) (b 1 y) (b 2 z)

def initial (b : Box A P) : Box A (P × Box A P) :=
  fun t => ⟨fun x => (b t x, b), fun _ _ h => (b t).injective (congrArg Prod.fst h)⟩

/-- Only vertices over the selected label lose their copy index. -/
def place [DecidableEq P] (q : Fin 3 → P) (u : Box V W) (t : Fin 3) :
    P × V ↪ P × (W ⊕ Box V W × V) where
  toFun x := (x.1, if x.1 = q t then .inl (u t x.2) else .inr (u, x.2))
  inj' := by
    rintro ⟨p, x⟩ ⟨p', y⟩ h
    obtain rfl : p = p' := congrArg Prod.fst h
    by_cases hq : p = q t
    · have hxy : u t x = u t y := by simpa [hq] using h
      rw [(u t).injective hxy]
    · simpa [hq] using h

def enlarge [DecidableEq P] (f : I → Box A (P × V)) (q : Fin 3 → P)
    (j : I × Box V W) : Box A (P × (W ⊕ Box V W × V)) :=
  fun t => (f j.1 t).trans (place q j.2 t)

theorem clean_enlarge [DecidableEq P] {f : I → Box A (P × V)} (hc : Clean f)
    (hs : Separated f) (q : Fin 3 → P) :
    Clean (enlarge (W := W) f q) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ t x x' y y' hx hy hne
  change place q u t (f i t x) = place q v t (f j t x') at hx
  change place q u t (f i t y) = place q v t (f j t y') at hy
  have huv : u = v := by
    by_contra hn
    have forced {a b : P × V} (h : place q u t a = place q v t b) : a.1 = q t := by
      have hp := congrArg Prod.fst h
      change a.1 = b.1 at hp
      by_contra hq
      simp [place, ← hp, hq, hn] at h
    exact hne (hs i t ((forced hx).trans (forced hy).symm))
  subst v
  exact Prod.ext (hc i j t x x' y y' ((place q u t).injective hx)
    ((place q u t).injective hy) hne) rfl

theorem stage (A : Type) [Finite A] [Finite P] (L : Finset (P × P × P)) :
    ∃ (I V : Type) (_ : Finite I) (_ : Finite V) (f : I → Box A (P × V)),
      Clean f ∧ Separated f ∧ Controls f L := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨Box A P, Box A P, inferInstance, inferInstance, initial, ?_, ?_, ?_⟩
    · exact fun _ _ _ _ _ _ _ h _ _ => congrArg Prod.snd h
    · exact fun i t => (i t).injective
    · exact fun _ => ⟨fun _ _ _ => false, fun b => ⟨b, fun _ _ => rfl,
        fun _ _ _ h => (notMem_empty _ h).elim⟩⟩
  | @insert p L hp ih =>
    obtain ⟨i, j, k⟩ := p
    obtain ⟨I, V, hI, hV, f, hc, hs, hd⟩ := ih
    obtain ⟨W, hW, hbox⟩ := exists_box V
    let q : Fin 3 → P := ![i, j, k]
    refine ⟨I × Box V W, W ⊕ Box V W × V, inferInstance, inferInstance, enlarge f q,
      clean_enlarge hc hs q, fun a t => hs a.1 t, ?_⟩
    intro c
    obtain ⟨u, d, hu⟩ := hbox fun x y z => c (i, .inl x) (j, .inl y) (k, .inl z)
    obtain ⟨g, hg⟩ := hd fun x y z => c (place q u 0 x) (place q u 1 y) (place q u 2 z)
    refine ⟨fun a b e => if (a, b, e) = (i, j, k) then d else g a b e, fun b => ?_⟩
    obtain ⟨a, ha, he⟩ := hg b
    refine ⟨(a, u), ha, fun x y z hm => ?_⟩
    change c (place q u 0 (f a 0 x)) (place q u 1 (f a 1 y)) (place q u 2 (f a 2 z)) = _
    dsimp only
    split
    next ht =>
      obtain ⟨h₀, h'⟩ := Prod.mk.inj ht
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
      have qi : q 0 = i := rfl
      have qj : q 1 = j := rfl
      have qk : q 2 = k := rfl
      simpa only [place, Embedding.coeFn_mk, ha, h₀, h₁, h₂, qi, qj, qk, ite_true] using
        hu (f a 0 x).2 (f a 1 y).2 (f a 2 z).2
    next ht => exact he x y z ((mem_insert.mp hm).resolve_left ht)

end Partite

/-- A family of boxes with the binary Ramsey property and with at most
one vertex per part in any pairwise intersection. -/
theorem exists_clean_boxes (A : Type) [Finite A] :
    ∃ (I T : Type) (_ : Finite I) (_ : Finite T) (f : I → Box A T),
      Clean f ∧ ∀ c : Coloring T,
        ∃ (i : I) (d : Bool), ∀ x y z, c (f i 0 x) (f i 1 y) (f i 2 z) = d := by
  classical
  obtain ⟨P, hP, hp⟩ := exists_box A
  let := Fintype.ofFinite P
  obtain ⟨I, V, hI, hV, f, hc, _, hd⟩ :=
    Partite.stage A (univ : Finset (P × P × P))
  refine ⟨I, P × V, hI, inferInstance, f, hc, fun c => ?_⟩
  obtain ⟨g, hg⟩ := hd c
  obtain ⟨b, d, hb⟩ := hp g
  obtain ⟨i, _, hi⟩ := hg b
  exact ⟨i, d, fun x y z => (hi x y z (mem_univ _)).trans (hb x y z)⟩

end TruthMines.Results.IntersectionEmbedding
