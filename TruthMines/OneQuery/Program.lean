-- SPDX-License-Identifier: MIT
module

public import TruthMines.OneQuery.Alphabet

/-!
# Polynomial-time register programs

A map has a single finite derivation valid at every scale. All arrays,
all iteration lengths and all accumulators have fixed polynomial shapes.
The only oracle instruction reads the background oracle on a prefix.
In particular neither maximization over bit strings nor the choice of
a different program for each scale is a primitive.
-/

@[expose] public section
namespace TruthMines.OneQuery
noncomputable section

open Classical

/-- Iterate the step for the first k indices. Out-of-range steps have no effect. -/
def drive {α : Type} {m : ℕ} (s : α) (f : Fin m → α → α) : ℕ → α
  | 0 => s
  | k+1 => if h : k < m then f ⟨k,h⟩ (drive s f k) else drive s f k

def run {α : Type} {m : ℕ} (s : α) (f : Fin m → α → α) : α := drive s f m

def initial {m : ℕ} (t : Fin m → Prop) (k : Fin m) : Fin k.val → Prop :=
  fun i => t ⟨i.val, i.isLt.trans k.isLt⟩

/-- The shape arguments are explicit, so each rule also fixes the resource
bounds of any intermediate registers. -/
inductive Poly (A : Oracle) : (X Y : Shape) → Map X Y → Prop where
  | arg {X} : Poly A X X (fun _ x => x)
  | comp {X Y Z} {f : Map Y Z} {g : Map X Y} :
    Poly A Y Z f → Poly A X Y g → Poly A X Z (fun n x => f n (g n x))
  | zero {X Y} : Poly A X Y (fun n _ => blank Y n)
  | lit {X} (b : Prop) : Poly A X .bit (fun _ _ => b)
  | unit {X} : Poly A X .unit (fun _ _ => ())
  | pair {X Y Z} {f : Map X Y} {g : Map X Z} :
    Poly A X Y f → Poly A X Z g → Poly A X (Y ⊗ₛ Z) (fun n x => (f n x, g n x))
  | fst {X Y Z} {f : Map X (Y ⊗ₛ Z)} :
    Poly A X (Y ⊗ₛ Z) f → Poly A X Y (fun n x => (f n x).1)
  | snd {X Y Z} {f : Map X (Y ⊗ₛ Z)} :
    Poly A X (Y ⊗ₛ Z) f → Poly A X Z (fun n x => (f n x).2)
  | eq {X Y} {f g : Map X Y} :
    Poly A X Y f → Poly A X Y g → Poly A X .bit (fun n x => f n x = g n x)
  | neg {X} {f : Lang X} :
    Poly A X .bit f → Poly A X .bit (fun n x => ¬ f n x)
  | both {X} {f g : Lang X} :
    Poly A X .bit f → Poly A X .bit g → Poly A X .bit (fun n x => f n x ∧ g n x)
  | either {X} {f g : Lang X} :
    Poly A X .bit f → Poly A X .bit g → Poly A X .bit (fun n x => f n x ∨ g n x)
  | iff {X} {f g : Lang X} :
    Poly A X .bit f → Poly A X .bit g → Poly A X .bit (fun n x => (f n x ↔ g n x))
  | imp {X} {f g : Lang X} :
    Poly A X .bit f → Poly A X .bit g → Poly A X .bit (fun n x => (f n x → g n x))
  | branch {X Y} {c : Lang X} {f g : Map X Y} :
    Poly A X .bit c → Poly A X Y f → Poly A X Y g →
    Poly A X Y (fun n x => if c n x then f n x else g n x)
  | vec {X Y p} {f : Map (X ⊗ₛ .idx p) Y} :
    Poly A (X ⊗ₛ .idx p) Y f → Poly A X (.vec p Y) (fun n x i => f n (x,i))
  | get {X Y p} {f : Map X (.vec p Y)} {i : Map X (.idx p)} :
    Poly A X (.vec p Y) f → Poly A X (.idx p) i → Poly A X Y (fun n x => f n x (i n x))
  | all {X p} {f : Lang (X ⊗ₛ .idx p)} :
    Poly A (X ⊗ₛ .idx p) .bit f → Poly A X .bit (fun n x => ∀ i : Ix p n, f n (x,i))
  | any {X p} {f : Lang (X ⊗ₛ .idx p)} :
    Poly A (X ⊗ₛ .idx p) .bit f → Poly A X .bit (fun n x => ∃ i : Ix p n, f n (x,i))
  | lt {X p q} {i : Map X (.idx p)} {j : Map X (.idx q)} :
    Poly A X (.idx p) i → Poly A X (.idx q) j →
    Poly A X .bit (fun n x => (i n x).val < (j n x).val)
  | splitIndex (p q : Bound) :
    Poly A (.idx (p*q)) (.idx p ⊗ₛ .idx q)
      (fun n i => (finProdFinEquiv (m := p.val n) (n := q.val n)).symm i)
  | encode {X Y} {f : Map X Y} :
    Poly A X Y f → Poly A X (bits Y.width) (fun n x => pack Y n (f n x))
  | decode {X} (Y : Shape) {f : Map X (bits Y.width)} :
    Poly A X (bits Y.width) f → Poly A X Y (fun n x => unpack Y n (f n x))
  | loop {X Y p} {s : Map X Y} {f : Map (X ⊗ₛ .idx p ⊗ₛ Y) Y} :
    Poly A X Y s → Poly A (X ⊗ₛ .idx p ⊗ₛ Y) Y f →
    Poly A X Y (fun n x => run (m := p.val n) (s n x) (fun i y => f n (x,i,y)))
  | read {X p} {w : Map X (bits p)} {k : Map X (.idx p)} :
    Poly A X (bits p) w → Poly A X (.idx p) k →
    Poly A X .bit (fun n x => A (k n x).val (initial (w n x) (k n x)))

abbrev P (A : Oracle) (X : Shape) (L : Lang X) := Poly A X .bit L

namespace Poly

variable {A : Oracle} {X Y Z : Shape}

theorem change {f g : Map X Y} (h : Poly A X Y f) (e : ∀ n x, f n x = g n x) :
    Poly A X Y g := (funext fun n => funext (e n) : f = g) ▸ h

theorem pull {g : Map Y Z} (hg : Poly A Y Z g) :
    Poly A (X ⊗ₛ Y) Z (fun n x => g n x.2) := hg.comp (.snd .arg)

theorem lift {g : Map X Z} (hg : Poly A X Z g) :
    Poly A (X ⊗ₛ Y) Z (fun n x => g n x.1) := hg.comp (.fst .arg)

end Poly

end
end TruthMines.OneQuery
