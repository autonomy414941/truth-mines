module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Statement: Upper bound on the critical probability for oriented site percolation

States the headline theorem `Claim.oriented_site_survival`: given a certificate
table `d` satisfying the finite integer-checkable drift, cone, and boundary
conditions `d.Tests (577 / 800)`, survival from a wet origin at `p = 577 / 800`
is at least `1 / 2` and the critical site probability on the oriented square
lattice is at most `577 / 800`.
-/

@[expose] public section

namespace TruthMines.Results.OrientedSiteSurvival

noncomputable section

open Finset

abbrev Col := ℕ →₀ ℝ
abbrev Pairing := Col →ₗ[ℝ] Col →ₗ[ℝ] ℝ
abbrev Tag := Option (Bool × Bool × Bool)
abbrev Row := List Bool
abbrev Ends := Bool → Col

def e (i : ℕ) : Col := Finsupp.single i 1

def mass : Col →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ => 1)

def weight (k : ℕ) : ℝ := k - 9 / 20

def interval : ℕ → Col
  | 0 => 0
  | k + 1 => interval k + weight (k + 1) • e (k + 1)

def ray : ℕ → Col
  | 0 => e 0
  | k + 1 => interval (k + 1)

/-- Finite cone membership. The largest column in these checks ends at 9. -/
def Small (x : Col) : Prop :=
  ∃ c : ℕ → ℝ, (∀ i < 10, 0 ≤ c i) ∧ x = ∑ i ∈ range 10, c i • ray i

def isolated (h : Bool) (x : Col) : Ends := fun s => if s = h then x else 0

/-- Bernoulli expectation at an eligible site, and a dry site otherwise. -/
def coin {E : Type} [AddCommGroup E] [Module ℝ E] (p : ℝ) (active : Bool) (f : Bool → E) : E :=
  if active then (1 - p) • f false + p • f true else f false

/-- Scan an input row from the left with previous bit `a`. Given the row,
the child between `a` and `b` is wet independently with probability `p`
if at least one of its two parents is wet. -/
def scan {E : Type} [AddCommGroup E] [Module ℝ E] (p : ℝ) : Bool → Row → (Row → E) → E
  | _, [], f => f []
  | a, b :: w, f => coin p (a || b) fun t => scan p b w (fun v => f (t :: v))

/-- The two sites just beyond the ends have dry outside parents. -/
def generation {E : Type} [AddCommGroup E] [Module ℝ E] (p : ℝ) (w : Row) (f : Row → E) : E :=
  scan p false (w ++ [false]) f

/-- Probability of at least one wet site after `n` further generations. -/
def reaches (p : ℝ) : ℕ → Row → ℝ
  | 0, w => if true ∈ w then 1 else 0
  | n + 1, w => generation p w (reaches p n)

/-- Start from a wet singleton (so the origin is conditioned wet). -/
def survival (p : ℝ) : ℝ := sInf (Set.range fun n => reaches p n [true])

def critical : ℝ := sInf {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ 0 < survival p}

structure Table where
  step : ℝ
  column : Bool → ℕ → ℕ → ℝ
  height : ℕ → ℝ
  corner : Bool × Bool × Bool → ℕ → ℕ → ℝ
  diag : ℤ → ℝ

namespace Table

variable (d : Table)

def g (i : ℕ) : ℝ := if i < 7 then d.height i else d.height 7 + (i : ℝ) - 7

def moment : Col →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ d.g

def stencil (j : ℕ) : Col :=
  d.step • e (j - 1) + (1 - 2 * d.step) • e j + d.step • e (j + 1)

def T (b : Bool) : Col →ₗ[ℝ] Col := Finsupp.linearCombination ℝ fun j =>
  if j < 7 then ∑ i ∈ range 8, d.column b j i • e i else d.stencil j

def kernel (tag : Tag) (i j : ℕ) : ℝ :=
  match tag with
  | none => d.g (min i j)
  | some a =>
    if i < 7 ∧ j < 7 then d.corner a i j
    else d.g (min i j) + if i + 3 < j ∨ j + 3 < i then 0 else d.diag (j - (i : ℤ))

def D (tag : Tag) : Pairing :=
  Finsupp.linearCombination ℝ fun i => Finsupp.linearCombination ℝ (d.kernel tag i)

/-- At the two ends of a padded input there is no intermediate wet bit. -/
def edge : Tag := some (false, false, false)

structure Boundary : Prop where
  pos : 0 < d.g 0
  dry : d.T false (e 0) = e 0
  wet : mass (d.T true (e 0)) ≤ 1 / 2
  total : ∀ i, i < 7 → mass (d.T false (e i)) = 1
  left : ∀ i, i < 7 → d.kernel edge 0 i = d.g 0
  right : ∀ i, i < 7 → d.kernel edge i 0 = d.g 0
  height : ∀ b i, i ≤ 7 → d.moment (d.T b (e i)) = d.g i
  symmetric : ∀ b i j, i < 12 → j < 12 →
    d.D none (d.T b (e i)) (e j) = d.D none (e i) (d.T b (e j))

/-- Subtract the motion of the upper endpoint of an interval, leaving
a contribution near the origin which does not depend on the endpoint. -/
def bottom (b : Bool) (k : ℕ) : Col :=
  d.T b (interval k) - interval k +
    (d.step * weight (k + 1)) • e k - (d.step * weight k) • e (k + 1)

structure ConeTest : Prop where
  step : 0 ≤ d.step
  limit : 9 * d.step ≤ 4
  short : ∀ b k, k ≤ 7 → Small (d.T b (ray k))
  base : ∀ b, Small (d.bottom b 8)

def forward (d : Table) : Row → Col → Col
  | [], x => x
  | b :: w, x => d.forward w (d.T b x)

/-- The average transfer for a child of `s` and `t`. -/
def Q (p : ℝ) (s t : Bool) : Col →ₗ[ℝ] Col := coin p (s || t) d.T

/-- At each step we know the current original and intermediate bits.
Sample the next intermediate bit `t`, emit an averaged transfer, and recurse. -/
def suffix (d : Table) (p : ℝ) : Bool → Row → Ends → Ends
  | _, [], y => y
  | b, c :: w, y => fun s =>
    coin p (b || c) fun t => d.Q p s t (d.suffix p c w y t)

/-- Move the cut past `b`, whose neighbors are `a` and `c`. The first generation
has adjacent bits `s` and `t`. Its child at the cut is `z`. -/
def gap (p : ℝ) (a b c : Bool) (x : Col) (y : Ends) : ℝ :=
  coin p (a || b) fun s => coin p (b || c) fun t => coin p (s || t) fun z =>
    d.D (some (b, c, t)) (d.T b x) (y t) - d.D (some (a, b, s)) x (d.T z (y t))

/-- Comparison with four original bits read on the left and three
transitions remaining to the right of `c`. -/
def test (p : ℝ) (b c : Bool) (u v : Row) (x : Col) (y : Ends) : ℝ :=
  d.gap p (u.getLastD false) b c (d.forward u x) (d.suffix p c v y)

def LocalTest (p : ℝ) : Prop :=
  ∀ (b c h : Bool) (u v : Row), u.length = 4 → v.length = 3 →
    ∀ i j : ℕ, i ≤ 16 → j ≤ 15 →
      0 ≤ d.test p b c u v (ray i) (isolated h (ray j))

structure Tests (d : Table) (p : ℝ) : Prop where
  nonneg : 0 ≤ p
  prob : p ≤ 1
  bound : d.Boundary
  cone : d.ConeTest
  windows : d.LocalTest p

end Table

/-- Conditional on a wet origin, survival at `p = 577 / 800` is at least `1 / 2`,
and the critical site probability on the oriented square lattice is at most `577 / 800`. -/
def Claim.oriented_site_survival : Prop :=
  ∀ (d : Table), d.Tests (577 / 800) →
    1 / 2 ≤ survival (577 / 800) ∧ critical ≤ 577 / 800

end

end TruthMines.Results.OrientedSiteSurvival
