module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TruthMines.Core.Combinatorics.StrongProductCapacity

/-!
# Statements for Row-Quotient Fraction Lattices and the Perturbation Conjecture

Defines the row-quotient lattice parameters (`width`, `count`, `overR`, `P0`, `Separated`,
`Near`, `fractionGraph`) and the Bohman perturbation matrices (`Bohman.half`, `Bohman.m`,
`Bohman.p`, `Bohman.q`, `Bohman.C`, `Bohman.truncated`, `Bohman.initial`, `Bohman.perturbed`),
together with the subgroup, fraction-graph, odd-cycle progression, and Buys–Polak–Zuiddam
perturbation conjecture claims.
-/

@[expose] public noncomputable section

open Finset SimpleGraph Matrix
open TruthMines.Core.Combinatorics
open scoped Classical

namespace TruthMines.Results.FractionLattices

def width (t b a : ℕ) := b * t + a

def count (t b a : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => t / b ^ i * width t b a ^ i + t % b ^ i * count t b a i

def overR {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  B.map fun z => (z : ℝ)

def P0 {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : Prop :=
  ∀ s : Finset ι, 0 ≤ (M.submatrix (fun i : s => i.val) (fun i : s => i.val)).det

/-- All representatives of every nonzero word attain the cyclic distance
threshold in at least one coordinate. -/
def Separated {d p : ℕ} (n b : ℕ) (H : AddSubgroup (Fin d → ZMod p)) : Prop :=
  ∀ w ∈ H, w ≠ 0 → ∀ v : Fin d → ℤ, (∀ i, (v i : ZMod p) = w i) →
    ∃ i, (b : ℤ) * p ≤ (n : ℤ) * |v i|

/-- The two residues have cyclic distance strictly less than b. -/
def Near {n : ℕ} (b : ℕ) (x y : Fin n) : Prop :=
  ∃ k : ℤ, |(x.val : ℤ) - y.val - n * k| < b

def fractionGraph (n b : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ Near b x y
  symm.symm _ _ h := ⟨h.1.symm, let ⟨k, hk⟩ := h.2; ⟨-k, by rw [← abs_neg]; convert hk using 2; simp only [mul_neg, sub_neg_eq_add]; omega⟩⟩
  loopless.irrefl _ h := h.1 rfl

namespace Bohman

def half (k ℓ : ℕ) := 2 ^ (k + 1) * (2 * ℓ + 1)

def m (k ℓ : ℕ) := ℓ * 2 ^ (k + 3) + 2 ^ (k + 2) + 1

def p (k ℓ : ℕ) :=
  ℓ * m k ℓ ^ (k + 2) + m k ℓ ^ (k + 1) * ((m k ℓ - 1) / 2)

def q (k ℓ : ℕ) := 2 * p k ℓ / m k ℓ

/-- The subdiagonal shift from the perturbation conjecture. -/
def C (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  .of fun i j => if i.val = j.val + 1 then 1 / 2 else 0

def truncated (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  .of fun i j => if i.val + 1 = d then 0 else C d i j

/-- Definition 3.11 specialized to (d,ℓ,2,1,2^(d−2)), before perturbation. -/
def initial (k ℓ : ℕ) : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
  .of fun i j =>
    if i = j then half k ℓ
    else if j < i then (ℓ : ℝ) * 2 ^ (k + 3 - (i.val - j.val + 1))
    else -(2 : ℝ) ^ (j.val - i.val - 1)

def perturbed (k ℓ : ℕ) : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
  initial k ℓ + (2 : ℝ) ^ (k + 1) •
    (truncated (k + 3) * (1 - C (k + 3))⁻¹)

end Bohman

/-! ## Claims -/

def Claim.subgroup : Prop :=
  ∀ {t b : ℕ}, 0 < t → 0 < b → ∀ (a d : ℕ),
    ∃ H : AddSubgroup (Fin d → ZMod (count t b a d)),
      Nat.card H = count t b a d ∧ Separated (width t b a) b H

def Claim.fraction_code : Prop :=
  ∀ {t b : ℕ}, 0 < t → 0 < b → ∀ (a d : ℕ),
    ∃ S : Finset (Fin d → Fin (width t b a)), S.card = count t b a d ∧
      ∀ x ∈ S, ∀ y ∈ S, (∀ i, Near b (x i) (y i)) → x = y

/-- A lower bound in every strong power of a fraction graph. -/
def Claim.fraction_bound : Prop :=
  ∀ {t b : ℕ}, 0 < t → 0 < b → ∀ (a d : ℕ),
    count t b a d ≤ (strongPower (fractionGraph (width t b a) b) d).indepNum

def Claim.cycle41 : Prop :=
  (203751695 : ℝ) / 10000000 < shannonCapacity (cycleGraph 41)

def Claim.cycle73 : Prop :=
  (364058182 : ℝ) / 10000000 < shannonCapacity (cycleGraph 73)

/-- On C₄₁, C₇₃, C₁₀₅, ... the deficit is strictly less than 1/8. -/
def Claim.progression : Prop :=
  ∀ j : ℕ,
    ((32*j+41 : ℕ) : ℝ) / 2 - 1/8 < shannonCapacity (cycleGraph (32*j+41))

/-- The earlier sixteenth-power lower bound lies below the threshold
used in `progression`, even if the negative term is omitted. -/
def Claim.comparison : Prop :=
  ∀ (j M : ℕ),
    16*M + (32*j+41) + 8 = (32*j+41)^2 →
    8^16 * ((M^4 + 6*M^2 + 14) * (32*j+41)^8) < (128*j+163)^16

/-- Both perturbation conjectures in Section 5 of Buys, Polak and Zuiddam,
including attainment of the lattice minimum. -/
def Claim.bohman_perturbation : Prop :=
  ∀ (k ℓ : ℕ),
    ∃ A B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ,
      overR B = Bohman.perturbed k ℓ ∧
      overR A = (Bohman.p k ℓ : ℝ) • (Bohman.perturbed k ℓ)⁻¹ ∧
      B.det = Bohman.p k ℓ ∧ A * B = (Bohman.p k ℓ : ℤ) • (1 : Matrix _ _ ℤ) ∧
      P0 (overR A - (Bohman.q k ℓ : ℝ) • (1 : Matrix _ _ ℝ)) ∧
      (∀ z ≠ 0, ∃ i, (Bohman.q k ℓ : ℤ) ≤ |(A *ᵥ z) i|) ∧
      (∃ z, A *ᵥ z ≠ 0 ∧ ∀ i, |(A *ᵥ z) i| ≤ (Bohman.q k ℓ : ℤ))

def Claim.bohman_independent_subgroup : Prop :=
  ∀ (k ℓ : ℕ),
    ∃ H : AddSubgroup (Fin (k + 3) → ZMod (Bohman.p k ℓ)), Nat.card H = Bohman.p k ℓ ∧
      ∀ w ∈ H, w ≠ 0 → ∀ v : Fin (k + 3) → ℤ, (∀ i, (v i : ZMod (Bohman.p k ℓ)) = w i) →
        ∃ i, (Bohman.q k ℓ : ℤ) ≤ |v i|

end TruthMines.Results.FractionLattices
