module

public import TruthMines.Results.IntersectionEmbedding.Crowns
public import TruthMines.Results.IntersectionEmbedding.Partite

/-!
# Gluing a labeled incidence matrix along three vertex classes

One row label and two column labels are shared. They are selected so that all
entries between the shared labels are zero.
-/

@[expose] public section

namespace TruthMines.Results.IntersectionEmbedding

open Function Finset

variable {L B I V W : Type}

abbrev Room (I V W : Type) := W ⊕ I × V

/-- Keep the copy index off the gluing locus, use a box on that locus. -/
def send (b : I → Box V W) (u : L → Option (Fin 3)) (p : I) (l : L) (x : V) :
    Room I V W :=
  match u l with
  | none => .inr (p, x)
  | some t => .inl (b p t x)

def move (b : I → Box V W) (u : L → Option (Fin 3)) (p : I) :
    L × V ↪ L × Room I V W where
  toFun x := (x.1, send b u p x.1 x.2)
  inj' := by
    rintro ⟨l, x⟩ ⟨m, y⟩ h
    obtain rfl : l = m := congrArg Prod.fst h
    have e : send b u p l x = send b u p l y := congrArg Prod.snd h
    cases hu : u l with
    | none => simpa [send, hu] using e
    | some t =>
      have he : b p t x = b p t y := by simpa [send, hu] using e
      rw [(b p t).injective he]

theorem outside (b : I → Box V W) (u : L → Option (Fin 3)) (p : I) (a : L × V)
    (h : u a.1 = none) : Exclusive (move b u) (move b u p a) := by
  have unique (q) (hq : Has (move b u) q (move b u p a)) : q = p := by
    obtain ⟨⟨l, v⟩, he⟩ := hq
    have hl : l = a.1 := congrArg Prod.fst he
    subst l
    have e : send b u q a.1 v = send b u p a.1 a.2 := congrArg Prod.snd he
    exact (Prod.mk.inj (Sum.inr.inj (by simpa only [send, h] using e :
      (Sum.inr (q, v) : Room I V W) = .inr (p, a.2)))).1
  exact fun q r hq hr => (unique q hq).trans (unique r hr).symm

theorem sparse_move {b : I → Box V W} (hb : Clean b)
    (u : L → Option (Fin 3)) (c : L → Bool)
    (hc : ∀ l m, u l ≠ none → u m ≠ none → c l = c m → l = m) :
    Sparse (move b u) (fun a => c a.1) := by
  rintro p q _ _ ⟨⟨l, x⟩, rfl⟩ ⟨⟨l', x'⟩, hx⟩ ⟨⟨m, y⟩, rfl⟩ ⟨⟨m', y'⟩, hy⟩ hne ht
  have hl : l' = l := congrArg Prod.fst hx
  have hm : m' = m := congrArg Prod.fst hy
  subst l' m'
  by_cases hu : u l = none
  · exact outside b u p (l, x) hu p q ⟨_, rfl⟩ ⟨_, hx⟩
  by_cases hv : u m = none
  · exact outside b u p (m, y) hv p q ⟨_, rfl⟩ ⟨_, hy⟩
  obtain rfl := hc l m hu hv ht
  obtain ⟨t, hlt⟩ := Option.ne_none_iff_exists'.mp hu
  have h₁ : b p t x = b q t x' := by simpa [move, send, hlt] using hx.symm
  have h₂ : b p t y = b q t y' := by simpa [move, send, hlt] using hy.symm
  exact hb p q t x x' y y' h₁ h₂ fun h => hne (by rw [h])

abbrev Table (B V : Type) := (Finset B × V) → (B × V) → Prop

/-- Edges only occur for a column label outside the row's label set. -/
def Respects (Z : Table B V) : Prop :=
  ∀ r x, Z r x → x.1 ∉ r.1

variable [DecidableEq B]

def rowSlot (s : Finset B) (t : Finset B) : Option (Fin 3) :=
  if t = s then some 0 else none

def colSlot (i j k : B) : Option (Fin 3) :=
  if k = i then some 1 else if k = j then some 2 else none

theorem off_slot {Z : Table B V} (hz : Respects Z) (b : I → Box V W)
    {s : Finset B} {i j : B} (hi : i ∈ s) (hj : j ∈ s) (p : I) (r : Finset B × V)
    (x : B × V) (he : Z r x) :
    Exclusive (move b (rowSlot s)) (move b (rowSlot s) p r) ∨
    Exclusive (move b (colSlot i j)) (move b (colSlot i j) p x) := by
  by_cases h : r.1 = s
  · right
    have h' := hz r x he
    rw [h] at h'
    have h₁ : x.1 ≠ i := fun e => h' (e.symm ▸ hi)
    have h₂ : x.1 ≠ j := fun e => h' (e.symm ▸ hj)
    exact outside b _ _ _ (by simp [colSlot, h₁, h₂])
  · exact Or.inl (outside b _ _ _ (by simp [rowSlot, h]))

theorem glue_table {Z : Table B V} (hz : Respects Z) (hf : CrownFree Z)
    {b : I → Box V W} (hb : Clean b) {s : Finset B} {i j : B} (hi : i ∈ s) (hj : j ∈ s) :
    Respects (glued Z (move b (rowSlot s)) (move b (colSlot i j))) ∧
    CrownFree (glued Z (move b (rowSlot s)) (move b (colSlot i j))) := by
  constructor
  · rintro _ _ ⟨p, r, x, rfl, rfl, he⟩
    exact hz r x he
  · apply hf.glued (fun x => decide (x.1 = i)) _ _ (off_slot hz b hi hj)
    · apply sparse_move hb (rowSlot s) (fun _ => false)
      simp [rowSlot]
    · apply sparse_move hb (colSlot i j) (fun x => decide (x = i))
      intro a d ha hd hc
      by_cases h : a = i
      · simpa [h, eq_comm] using hc
      have h' : d ≠ i := by simpa [h] using hc
      have e : a = j := by simpa [colSlot, h] using ha
      have e' : d = j := by simpa [colSlot, h'] using hd
      exact e.trans e'.symm

end TruthMines.Results.IntersectionEmbedding
