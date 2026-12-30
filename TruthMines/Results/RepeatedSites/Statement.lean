module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Repeated coordinates and a limitation of comparison by stars

The local estimate uses one Euclidean site per colour, allowing a colour to occur
many times. The obstruction holds even when centre and group decisions at each
cut are allowed to depend on the entire permutation, without geometric constraints.
All logarithmic rates in the exponential assertion are in natural units.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RepeatedSites

open Finset
open scoped BigOperators Classical

/-- A leaf with k letters, counted with arbitrary repetitions in its colour
histogram, admits a supplier in the positive simplex of length 1/√k saving
at least half a unit in total distance to the coordinate vectors. -/
def Claim.supplier : Prop :=
  ∀ (J : Type) [Fintype J] (n : J → ℕ) (k : ℝ), 0 < k →
    (∑ j, (n j : ℝ)) = k →
    ∃ y : J → ℝ, (∀ j, 0 ≤ y j) ∧ (∑ j, y j) ≤ 1 ∧ (∑ j, y j ^ 2) = 1 / k ∧
      1 / 2 ≤ ∑ j, (n j : ℝ) * (1 - √(1 - 2 * y j + ∑ u, y u ^ 2))

/-- A pointwise surplus at one threshold. The tariff a is in alphabet units.
The threshold profile x takes values in [0,1]. In an actual cut all x, b, c
are binary. A supplier on the far side of the cut changes x to one half. -/
def surplus {I J : Type} [Fintype I] [Fintype J] (g : I → J)
    (x : I → ℝ) (a : ℝ) (b : J → ℝ) (c : ℝ) : ℝ :=
  min (∑ i, x i) (Fintype.card I / 2 : ℝ) -
    (∑ i, (x i + b (g i) * (1 / 2 - x i))) -
    a / 2 * ∑ j, |b j - c|

/-- An average upper bound uniform over the shape and all adaptive decisions.
No independence of the supplier flags from the assignment is required. -/
def Claim.adaptive : Prop :=
  ∀ (I J : Type) [Fintype I] [Nonempty I] [Fintype J] (g : I → J)
    (x : I → ℝ) (a : ℝ) (b : Equiv.Perm I → J → ℝ) (c : Equiv.Perm I → ℝ),
    (∀ i, x i ∈ Set.Icc 0 1) → 0 < a →
    (∀ π j, b π j ∈ Set.Icc 0 1) → (∀ π, c π ∈ Set.Icc 0 1) →
    (𝔼 π : Equiv.Perm I, surplus g (x ∘ π) a (b π) (c π)) ≤
      min (Fintype.card I / (8 * a)) (√((Fintype.card I : ℝ) * Fintype.card J) / 2)

/-- Arbitrary mixtures of threshold tests with a fixed output profile at
each threshold. The total mass bound corresponds to dividing the integrated
range by the width. If the logarithmic charge H reaches the indicated level,
the averaged comparison sum cannot be strictly less than one. -/
def Claim.obstruction : Prop :=
  ∀ (I J T : Type) [Fintype I] [Nonempty I] [Fintype J] [Fintype T]
    (g : I → J) (x : T → I → ℝ) (μ : T → ℝ) (a w H : ℝ)
    (b : T → Equiv.Perm I → J → ℝ) (c : T → Equiv.Perm I → ℝ),
    (∀ t i, x t i ∈ Set.Icc 0 1) → (∀ t, 0 ≤ μ t) → (∑ t, μ t) ≤ 2 →
    0 < a → 0 ≤ w →
    (∀ t π j, b t π j ∈ Set.Icc 0 1) → (∀ t π, c t π ∈ Set.Icc 0 1) →
    w * min (Fintype.card I / (4 * a)) (√((Fintype.card I : ℝ) * Fintype.card J)) ≤ H →
    1 ≤ 𝔼 π : Equiv.Perm I, Real.exp (H - w *
      ∑ t, μ t * surplus g (x t ∘ π) a (b t π) (c t π))

/-- Local assignments match the slots placed at j to the positions
delegated to j. A mismatch of cardinalities simply gives an empty type. -/
abbrev Local {I P J : Type} (σ : I → J) (f : P → J) (j : J) :=
  {i // σ i = j} ≃ {p // f p = j}

/-- In a weighted sum over bijections, the placement of every slot may
depend on the full colour profile. Once the profile and the delegation
of positions are fixed, the sums over local matchings factor, in all
characteristics and with multiplicity one. -/
def Claim.regrouping : Prop :=
  ∀ (I P C J R : Type) [Fintype I] [Fintype P] [Fintype C] [Fintype J]
    [CommSemiring R] (colour : P → C) (place : (I → C) → I → J)
    (w : I → P → R),
    (∑ e : I ≃ P, ∏ i, w i (e i)) =
      ∑ χ : I → C, ∑ f : P → J, ∏ j, ∑ τ : Local (place χ) f j,
        ∏ i : {u // place χ u = j},
          if χ i.val = colour (τ i).val then w i.val (τ i).val else 0

/-- Move toward all colours seen at the slots by the same 1/b in each
present coordinate. The total number of possible sites for a fixed palette
is at most its number of subsets, independent of the total degree. -/
def Claim.palette : Prop :=
  ∀ (I C : Type) [Fintype I] [Fintype C] (χ : I → C) (b : ℝ),
    1 ≤ b → (Fintype.card I : ℝ) ≤ b →
    let y : C → ℝ := fun j => if ∃ i, χ i = j then 1 / b else 0
    (∑ j, y j ^ 2) ≤ 1 / b ∧
      ∀ i, √(1 - 2 * y (χ i) + ∑ j, y j ^ 2) ≤ 1 - 1 / (2 * b)

/-- A link to a colour with n positions sends a subset and its k letters.
Despite allowing inconsistent subsets on different links, the entire product
of their dimensions incurs at most a factor (e times the number of sites)
per position beyond the alphabet itself. -/
def Claim.payload : Prop :=
  ∀ (J : Type) [Fintype J] [Nonempty J] (n q : ℕ) (k : J → ℕ),
    (∑ j, k j) = n →
    (∏ j, (n.choose (k j) : ℝ) * (q : ℝ) ^ k j) ≤
      (Real.exp 1 * Fintype.card J * q : ℝ) ^ n

/-- The shape after suppressing one-sided product splits. -/
inductive Shape : Type where
  | slot
  | fork (left right : Shape)

def Shape.slots : Shape → ℕ
  | .slot => 1
  | .fork l r => l.slots + r.slots

/-- Connected pieces with at most b slots. The first output counts slots
attached to the parent and the second counts cut edges. One may cut the
edge to a dummy parent, which only overcounts the edges in the actual tree. -/
inductive Chop (b : ℕ) : Shape → ℕ → ℕ → Prop where
  | slot (h : 1 ≤ b) : Chop b .slot 1 0
  | join {l r : Shape} {x y u v : ℕ} (L : Chop b l x u) (R : Chop b r y v)
      (h : x + y ≤ b) : Chop b (.fork l r) (x + y) (u + v)
  | close {T : Shape} {x u : ℕ} (c : Chop b T x u) (h : 0 < x) : Chop b T 0 (u + 1)

/-- At most one cut per m slots for pieces of capacity 2m. -/
def Claim.cutting : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ T : Shape, ∃ r u, Chop (2 * m) T r u ∧ r < m ∧
    r + u * m ≤ T.slots

def firstSum {n : ℕ} (f : Finset (Fin n) → ℝ) (k : ℕ) : ℝ :=
  ∑ π : Equiv.Perm (Fin n), f ((univ.filter fun i : Fin n => i.val < k).image π)

/-- For a submodular set function, average over the assignments to a
fixed descending list of heights. If the heights sum to zero, the lower
bound depends only on the two half sums and the endpoints. One can
also apply this to expected order statistics. -/
def Claim.halves : Prop :=
  ∀ (r : ℕ) (f : Finset (Fin (r+r)) → ℝ) (g : ℕ → ℝ),
    (∀ (S : Finset (Fin (r+r))) (i j : Fin (r+r)), i ≠ j →
      f S + f (insert i (insert j S)) ≤ f (insert i S) + f (insert j S)) →
    (∀ ⦃i j⦄, j < r+r → i ≤ j → g j ≤ g i) →
    (∑ i ∈ range (r+r), g i) = 0 →
    (∑ i ∈ range r, g i) * (2 * firstSum f r - firstSum f 0 - firstSum f (r+r)) ≤
      r * ∑ i ∈ range (r+r), g i * (firstSum f (i+1) - firstSum f i)

end TruthMines.Results.RepeatedSites
