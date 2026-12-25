module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Logic.Relation

/-!
# Statements for Coupling Monotonicity of the Ising Heat-Bath Spectral Gap

Defines ferromagnetic Ising bond weights, zero-field heat-bath dynamics (`generator`, `gap`),
slow modes (`Slow`), uniform weak backgrounds (`Weak`), maximum-degree-two backgrounds
(`MaxDegTwo`), single-bond strengthening (`strengthen`), and the four headline claims.
-/

@[expose] public noncomputable section

open scoped Classical
open Finset

namespace TruthMines.Results.IsingGap

variable {V : Type*}

abbrev State (V : Type*) := V → Bool
abbrev Obs (V : Type*) := State V → ℝ

def spin (i : V) (x : State V) : ℝ := if x i then 1 else -1

def rev (x : State V) : State V := fun i => !(x i)

variable [DecidableEq V]

def flipAt (i : V) (x : State V) : State V := fun j => if i = j then !(x j) else x j

def avg (i : V) (f : Obs V) : Obs V := fun x => (f x + f (flipAt i x)) / 2

def part (i : V) (f : Obs V) : Obs V := fun x => (f x - f (flipAt i x)) / 2

def diff (i : V) (f : Obs V) : Obs V := spin i * part i f

def Increasing (f : Obs V) : Prop := ∀ i x, 0 ≤ diff i f x

def Antisymmetric (f : Obs V) : Prop := ∀ x, f (rev x) = -f x

abbrev Bonds (V : Type*) := V → V → ℝ

structure Ferromagnetic (J : Bonds V) : Prop where
  symm : ∀ i j, J i j = J j i
  diag : ∀ i, J i i = 0
  nonneg : ∀ i j, 0 ≤ J i j

def strength (J : Bonds V) (i j : V) : ℝ := Real.tanh (J i j)

variable [Fintype V]

def fieldAt (J : Bonds V) (i : V) (x : State V) : ℝ := ∑ j, J i j * spin j x

def bias (J : Bonds V) (i : V) : Obs V := fun x => Real.tanh (fieldAt J i x)

def logWeight (J : Bonds V) (x : State V) : ℝ :=
  (∑ i, spin i x * fieldAt J i x) / 2

def gibbs (J : Bonds V) (x : State V) : ℝ := Real.exp (logWeight J x)

/-- Inner product, up to a single positive normalizing factor. -/
def pairing (J : Bonds V) (f g : Obs V) : ℝ := ∑ x, gibbs J x * f x * g x

def Centered (J : Bonds V) (f : Obs V) : Prop := pairing J f 1 = 0

def update (J : Bonds V) (i : V) (f : Obs V) : Obs V := avg i f + bias J i * diff i f

def residual (J : Bonds V) (i : V) (f : Obs V) : Obs V := f - update J i f

/-- Negative of the continuous-time generator. -/
def generator (J : Bonds V) (f : Obs V) : Obs V := ∑ i, residual J i f

/-- Variational spectral gap of the rate-one-per-site heat-bath chain. -/
def gap (J : Bonds V) : ℝ :=
  sInf {r : ℝ | ∃ f : Obs V, Centered J f ∧ f ≠ 0 ∧
    r = pairing J f (generator J f) / pairing J f f}

structure Slow (J : Bonds V) (f : Obs V) : Prop where
  nonzero : f ≠ 0
  odd : Antisymmetric f
  increasing : Increasing f
  eigen : generator J f = gap J • f

def Weak (J : Bonds V) : Prop := ∀ i, ∑ j, strength J i j ≤ 1 / 1024

def signal (J : Bonds V) (f : Obs V) (i : V) : ℝ := pairing J f (spin i)

/-- Add `t` to the two symmetric entries for the edge `{i, j}`. -/
def strengthen (J : Bonds V) (i j : V) (t : ℝ) : Bonds V := fun a b =>
  J a b + (if a = i ∧ b = j then t else 0) + (if a = j ∧ b = i then t else 0)

/-- Every vertex has at most two nonzero incident couplings. -/
def MaxDegTwo (J : Bonds V) : Prop :=
  ∀ i : V, (univ.filter fun j => J i j ≠ 0).card ≤ 2

/-- Quantitative single-bond spectral-gap drop in a uniform weak background. -/
def Claim.gap_drop.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {J : Bonds V} {i j : V} {s t : ℝ} {f : Obs V},
    Ferromagnetic J → Weak J → i ≠ j → 0 ≤ s → s ≤ t → Slow J f →
    (Real.tanh t - Real.tanh s) * (signal J f i * signal J f j) ≤
      4 * pairing J 1 1 * pairing J f f * (gap (strengthen J i j s) - gap (strengthen J i j t))

/-- Strengthening a single ferromagnetic interaction never accelerates relaxation in an arbitrary
weak background. -/
def Claim.gap_antitone.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {J : Bonds V} {i j : V} {s t : ℝ},
    Ferromagnetic J → Weak J → i ≠ j → 0 ≤ s → s ≤ t →
    gap (strengthen J i j t) ≤ gap (strengthen J i j s)

/-- Strict single-bond monotonicity in a connected weak background. -/
def Claim.gap_strictAnti.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {J : Bonds V} {i j : V} {s t : ℝ},
    Ferromagnetic J → Weak J →
    (∀ a b, Relation.ReflTransGen (fun k l => J k l ≠ 0) a b) →
    i ≠ j → 0 ≤ s → s < t →
    gap (strengthen J i j t) < gap (strengthen J i j s)

/-- Unconditional single-bond spectral-gap monotonicity on any finite ferromagnetic background of
maximum degree at most `2`. -/
def Claim.gap_antitone_maxDegTwo.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {J : Bonds V},
    Ferromagnetic J → MaxDegTwo J →
    ∀ {i j : V}, i ≠ j → ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
    gap (strengthen J i j t) ≤ gap (strengthen J i j s)

end TruthMines.Results.IsingGap
