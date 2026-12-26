module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset

/-!
# Statements for Hard-Square Uniqueness Through Activity 2.88

Declares the finite hard-core lattice model, Gibbs cylinder laws, contraction
grid, shell test, and the certified uniqueness claim `Claim.square_lattice_uniqueness`.
-/

@[expose] public section

namespace TruthMines.Results.HardSquareMixing
noncomputable section

open Real Set

def tangent (A r c t x : ℝ) :=
  (r + x - log (1 + r)) / (1 + r) * (c + t * log (A / r)) - t * (x - log (1 + r))

abbrev Site := ℤ × ℤ
abbrev Region := Finset Site

def steps : Region := {(1, 0), (-1, 0), (0, 1), (0, -1)}

def near (v : Site) : Region := steps.image (v + ·)

def Independent (I : Region) : Prop := ∀ v ∈ I, ∀ w ∈ I, w ∉ near v

open scoped Classical in
def configurations (V : Region) := V.powerset.filter Independent

def partition (a : Site → ℝ) (V : Region) : ℝ := ∑ I ∈ configurations V, ∏ v ∈ I, a v

abbrev Observable := Region → ℝ

def mass (a : Site → ℝ) (V : Region) (f : Observable) : ℝ :=
  ∑ I ∈ configurations V, (∏ v ∈ I, a v) * f I

def average (a : Site → ℝ) (V : Region) (f : Observable) : ℝ :=
  mass a V f / partition a V

def Valid {ι : Type} (D : ι → Region) : Region → List (Site × ι) → Prop
  | gone, [] => steps ⊆ gone
  | gone, (d, i) :: l =>
    d ∈ steps ∧ (∀ e ∈ D i, d + e ∈ gone) ∧ Valid D (insert d gone) l

structure Geometry (ι : Type) where
  holes : ι → Region
  slots : ι → List (Site × ι)
  root : ι
  empty : holes root = ∅
  valid : ∀ i, Valid holes (insert 0 (holes i)) (slots i)

def charge {ι : Type} (c : ι → ℝ) (l : List (Site × ι)) := (l.map (fun p => c p.2)).sum

/-- Only indices up to and including `m` are used. -/
structure Grid {ι : Type} (g : Geometry ι) (A U α : ℝ) where
  m : ℕ
  hm : 0 < m
  knot : ℕ → ℝ
  origin : knot 0 = 0
  last : log (1 + A) ≤ knot m
  strict : ∀ k < m, knot k < knot (k + 1)
  value : ι → ℕ → ℝ
  bounds : ∀ i k, k ≤ m → value i k ∈ Icc 1 U
  test : ∀ i k, k < m → ∃ t c r,
    0 ≤ t ∧ (∀ j, 0 ≤ c j) ∧ 0 < r ∧ r ≤ A ∧
    (∀ j h, h ≤ m → value j h ≤ c j + t * knot h) ∧
    (∀ h, h = k ∨ h = k + 1 →
      tangent A r (charge c (g.slots i)) t (knot h) ≤ α * value i h)

def color (v : Site) : Bool := decide ((v.1 + v.2) % 2 = 0)

def Reads (K : Region) (f : Observable) : Prop := ∀ I, f I = f (I ∩ K)

def uniform (t : ℝ) : Site → ℝ := fun _ => t

def recolor (swap b : Bool) : Bool := if swap then !b else b

structure Symmetry (e : Site ≃ Site) (swap : Bool) : Prop where
  edges : ∀ v w, e w ∈ near (e v) ↔ w ∈ near v
  parity : ∀ v, color (e v) = recolor swap (color v)

inductive Balanced : Observable → Prop
  | odd {f : Observable} {K : Region} {e : Site ≃ Site} (hf : Reads K f)
      (he : Symmetry e true) : Balanced (fun I => f I + f (I.image e))
  | even {f : Observable} {K : Region} {e : Site ≃ Site} (hf : Reads K f)
      (he : Symmetry e false) : Balanced (fun I => f I + -f (I.image e))
  | add {f g : Observable} (hf : Balanced f) (hg : Balanced g) :
      Balanced (fun I => f I + g I)

def allowed (U J : Region) : Region := U \ J.biUnion near

structure Surrounds (U B : Region) : Prop where
  disjoint : Disjoint U B
  cover : ∀ v ∈ U, ∀ w ∈ near v, w ∉ U → w ∈ B

/-- Average with the specified shell configuration `J`. -/
def inside (a : Site → ℝ) (U : Region) (f : Observable) (J : Region) :=
  average a (allowed U J) (fun K => f (K ∪ J))

def onShell (a : Site → ℝ) (U B : Region) (f : Observable) (I : Region) :=
  inside a U f (I ∩ B)

/-- All obligations are finite for the specified patches and test tables.
The last condition concerns only comparable pairs differing in one bit. -/
structure ShellTest (t : ℝ) (U B : Region) (f : Observable) : Prop where
  surround : Surrounds U B
  center : 0 ∈ U
  even : ∀ v ∈ B, color v = true
  localTest : Reads (U ∪ B) f
  paired : Balanced f
  check : ∀ J ⊆ B, ∀ v ∈ B, v ∉ J →
    let g := inside (uniform t) U f
    (allowed U (insert v J) = allowed U J ∧ g (insert v J) = g J) ∨
      g (insert v J) < g J

abbrev Law := Region → Region → ℝ

def expectation (P : Law) (K : Region) (f : Observable) :=
  ∑ I ∈ configurations K, P K I * f I

structure Gibbs (a : Site → ℝ) (P : Law) : Prop where
  nonnegative : ∀ K I, 0 ≤ P K I
  support : ∀ K I, I ∉ configurations K → P K I = 0
  total : ∀ K, ∑ I ∈ configurations K, P K I = 1
  consistent : ∀ K S, K ⊆ S → ∀ f, Reads K f → expectation P K f = expectation P S f
  dlr : ∀ U B, Surrounds U B → ∀ f, Reads (U ∪ B) f →
    expectation P (U ∪ B) f = expectation P B (onShell a U B f)

/-- The hypotheses are the objects checked by the grid and shell replays.
The conclusion includes existence and compares arbitrary Gibbs laws. -/
def Claim.square_lattice_uniqueness : Prop :=
  ∀ {ι : Type} {g : Geometry ι},
    Grid g (11 / 4) (10 ^ 8) (4999 / 5000) →
    (∀ t : ℝ, 11 / 4 < t → t ≤ 72 / 25 → ∃ U B f, ShellTest t U B f) →
    ∀ (t : ℝ), 0 < t → t ≤ 72 / 25 → ∃! P : Law, Gibbs (uniform t) P

end
end TruthMines.Results.HardSquareMixing
