module

public import TruthMines.Results.TriangularPacking.Boxes

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularPacking

/-!
## A certificate for small packings

List each box by three pairs of endpoints. Each pair is tested
for distinctness. For any two different entries there must be
an axis on which all four cross comparisons give inequalities.
-/

namespace Tile

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Row (n : ℕ) := Edge n × Edge n × Edge n

variable {n : ℕ}

def side (p : Edge n) (b : Bool) := if b then p.2 else p.1

def box (r : Row n) : Box (Fin n) :=
  ⟨side r.1, side r.2.1, side r.2.2⟩

def good (p : Edge n) : Bool := p.1 != p.2

def apart (p q : Edge n) : Bool :=
  p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2

def separated (p q : Row n) : Bool :=
  apart p.1 q.1 || apart p.2.1 q.2.1 || apart p.2.2 q.2.2

def valid (f : Fin n → Fin n → Fin n → Bool) (p : Row n) : Bool :=
  good p.1 && good p.2.1 && good p.2.2 &&
    [false, true].all fun i => [false, true].all fun j => [false, true].all fun k =>
      f ((box p).x i) ((box p).y j) ((box p).z k)

private theorem distinct {p : Edge n} (hp : good p) : Function.Injective (side p) := by
  simp [good] at hp
  rintro (_|_) (_|_) h <;> simp_all [side, Ne.symm hp]

private theorem no_meet {p q : Edge n} (hp : apart p q) (i j : Bool) :
    side p i ≠ side q j := by
  simp [apart] at hp
  cases i <;> cases j <;> simp [side, hp]

private theorem no_overlap {p q : Row n} (h : separated p q) (i j k a b c : Bool)
    (hx : (box p).x i = (box q).x a) (hy : (box p).y j = (box q).y b)
    (hz : (box p).z k = (box q).z c) : False := by
  simp only [separated, Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact no_meet h _ _ hx
  · exact no_meet h _ _ hy
  · exact no_meet h _ _ hz

theorem certify (l : List (Row n)) (f : Fin n → Fin n → Fin n → Bool)
    (hv : l.all (valid f)) (hp : l.Pairwise (fun p q => separated p q = true)) :
    Fits (fun x y z => f x y z = true) l.length := by
  simp only [List.all_eq_true, valid, Bool.and_eq_true] at hv
  refine ⟨Fin l.length, inferInstance, fun i => box (l.get i), Fintype.card_fin _, ?_, ?_⟩
  · intro i j a b c d e g hx hy hz
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact (no_overlap (List.pairwise_iff_get.mp hp i j hij) a b c d e g hx hy hz).elim
    · obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, _⟩ := hv _ (l.get_mem i)
      exact ⟨rfl, distinct h₁ hx, distinct h₂ hy, distinct h₃ hz⟩
    · exact (no_overlap (List.pairwise_iff_get.mp hp j i hji) d e g a b c
        hx.symm hy.symm hz.symm).elim
  · intro i a b c
    have mem : ∀ t : Bool, t ∈ [false, true] := by decide
    exact (hv _ (l.get_mem i)).2 a (mem a) b (mem b) c (mem c)

end Tile

/-- At most one coordinate can take the extra symbol 4. -/
def face5 (x y z : Fin 5) : Bool :=
  (x < 4 || y < 4) && (y < 4 || z < 4) && (z < 4 || x < 4)

/-- The face perpendicular to the first axis is reserved when the
other two letters lie in opposite four-sets and the first letter
is the first element in the second letter's four-set. -/
def free (x y z : ℕ) : Bool :=
  y >= 8 || z >= 8 || y / 4 == z / 4 || x != 4 * (y / 4)

def paired {n : ℕ} (x y z : Fin n) : Bool :=
  (x.val < 8 || y.val < 8 || z.val < 8) &&
    free x y z && free y z x && free z x y

end TruthMines.Results.TriangularPacking
