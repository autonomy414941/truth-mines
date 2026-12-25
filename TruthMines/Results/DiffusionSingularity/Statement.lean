module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Tactic.DeriveFintype

/-!
# Statements for Finite-Time Blowup in Detailed-Balanced Reaction-Diffusion Systems

Declares the species index type (`Site`, `MainSlot`, `Aux`, `Channel`, `Species`), mass-action
kinetics (`mono`, `Exchange`, `field`, `Detailed`, `counts`, `ComplexBalanced`), classical
Neumann PDE solutions (`Evolution`, `state`, `cylinder`, `ClassicalSolution`, `Compatible`),
and the main claim (`Claim.detailed_balance_blowup`).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Set Real Filter Topology
open scoped ContDiff

inductive Site (ι : Type) where
  | low
  | high
  | slot : ι → Site ι
  deriving DecidableEq, Fintype

inductive MainSlot where
  | drive | brake | slowFill | fastFill
  deriving DecidableEq

instance : Fintype MainSlot :=
  ⟨{.drive,.brake,.slowFill,.fastFill}, by intro i; cases i <;> simp⟩

/-- Auxiliary coordinates generate the positivity constraints used in
the construction. Each must also solve its own equation. -/
inductive Aux where
  | left | right | guard | inner | outer | near | far | joint
  deriving DecidableEq

instance : Fintype Aux :=
  ⟨{.left,.right,.guard,.inner,.outer,.near,.far,.joint}, by intro i; cases i <;> simp⟩

abbrev Channel := MainSlot ⊕ Aux
abbrev Species := Site Channel

def mono {J R : Type} [CommMonoid R] (x : J → R) (u : List J) : R := (u.map x).prod

structure Exchange (J : Type) where
  src : List J
  dst : List J
  forward : ℝ
  reverse : ℝ

namespace Exchange

def balanced {J : Type} (r : Exchange J) (e : J → ℝ) : Prop :=
  0 < r.forward ∧ 0 < r.reverse ∧
    r.forward * mono e r.src = r.reverse * mono e r.dst

def force {J : Type} [DecidableEq J] (r : Exchange J) (x : J → ℝ) (i : J) : ℝ :=
  (r.forward * mono x r.src - r.reverse * mono x r.dst) *
    ((r.dst.count i : ℝ) - r.src.count i)

end Exchange

def field {J : Type} [DecidableEq J] (L : List (Exchange J)) (x : J → ℝ) (i : J) :=
  (L.map (fun r => r.force x i)).sum

def Detailed {J : Type} (L : List (Exchange J)) (e : J → ℝ) : Prop :=
  (∀ i, 0 < e i) ∧ ∀ r ∈ L, r.balanced e

/-- Equality of complexes means equality of all multiplicities. -/
def counts {J : Type} [DecidableEq J] (l : List J) : J → ℕ := fun i => l.count i

namespace Exchange

def outgoing {J : Type} [DecidableEq J] [Fintype J]
    (r : Exchange J) (e : J → ℝ) (y : J → ℕ) :=
  (if counts r.src = y then r.forward * mono e r.src else 0) +
  (if counts r.dst = y then r.reverse * mono e r.dst else 0)

def incoming {J : Type} [DecidableEq J] [Fintype J]
    (r : Exchange J) (e : J → ℝ) (y : J → ℕ) :=
  (if counts r.src = y then r.reverse * mono e r.dst else 0) +
  (if counts r.dst = y then r.forward * mono e r.src else 0)

end Exchange

def ComplexBalanced {J : Type} [DecidableEq J] [Fintype J]
    (L : List (Exchange J)) (e : J → ℝ) : Prop :=
  (∀ i, 0 < e i) ∧ ∀ y : J → ℕ,
    (L.map fun r => r.outgoing e y).sum = (L.map fun r => r.incoming e y).sum

abbrev Evolution (J : Type) := J → ℝ → ℝ → ℝ

def state {J : Type} (u : Evolution J) (t x : ℝ) : J → ℝ := fun i => u i t x

def cylinder (T : ℝ) := Ico (0:ℝ) T ×ˢ Icc (-π) π

/-- Componentwise classical equations, with no derivative required at
time zero, one-sided Neumann data, and the PDE only in the open interval.
These weak regularity requirements also suffice for uniqueness. -/
structure ClassicalSolution {J : Type} [DecidableEq J] (d : J → ℝ)
    (L : List (Exchange J)) (T : ℝ) (u : Evolution J) : Prop where
  continuous : ∀ i, ContinuousOn (fun p : ℝ × ℝ => u i p.1 p.2) (cylinder T)
  neumann : ∀ i t, t ∈ Ioo 0 T → ∀ x, x = -π ∨ x = π →
    HasDerivWithinAt (u i t) 0 (Icc (-π) π) x
  space : ∀ i t, t ∈ Ioo 0 T → ∀ x, x ∈ Ioo (-π) π →
    DifferentiableAt ℝ (u i t) x ∧ DifferentiableAt ℝ (deriv (u i t)) x
  pde : ∀ i t, t ∈ Ioo 0 T → ∀ x, x ∈ Ioo (-π) π →
    HasDerivAt (fun r => u i r x)
      (d i * deriv (deriv (u i t)) x + field L (state u t x) i) t

/-- Smooth positive initial functions satisfying the Neumann condition. -/
def Compatible {J : Type} (u : J → ℝ → ℝ) : Prop :=
  ∀ i, ContDiff ℝ ∞ (u i) ∧ (∀ x ∈ Icc (-π) π, 0 < u i x) ∧
    HasDerivAt (u i) 0 (-π) ∧ HasDerivAt (u i) 0 π

/-- Finite-time interior blowup in a homogeneous, detailed-balanced
mass-action system with constant positive diffusivities. The data are
smooth, strictly positive, and Neumann compatible. Even a classical
solution without a sign requirement cannot exist past time 1/16. -/
def Claim.detailed_balance_blowup : Prop :=
  ∃ (d e : Species → ℝ) (N : ℕ) (L : List (Exchange Species)) (u : Evolution Species),
    Fintype.card Species = 14 ∧ (∀ i, 0 < d i) ∧ (∃ i j, d i ≠ d j) ∧
    Detailed L e ∧ ComplexBalanced L e ∧ L ≠ [] ∧
    (∀ r ∈ L, counts r.src ≠ counts r.dst ∧ r.src.length = N ∧ r.dst.length = N) ∧
    Compatible (fun i => u i 0) ∧ ClassicalSolution d L (1/16) u ∧
    (∀ i t x, t < 1/16 → ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => u i q.1 q.2) (t,x)) ∧
    (∀ i t x, t ∈ Ico 0 (1/16) → 0 < u i t x) ∧
    (∃ i, Tendsto (fun t => u i t 0) (𝓝[<] (1/16)) atTop) ∧
    ∀ T : ℝ, 1/16 < T → ∀ v : Evolution Species,
      (∀ i x, x ∈ Icc (-π) π → v i 0 x = u i 0 x) → ¬ ClassicalSolution d L T v

end TruthMines.Results.DiffusionSingularity
