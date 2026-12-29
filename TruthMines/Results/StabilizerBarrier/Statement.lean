module

public import TruthMines.Results.StabilizerEnergy.Statement
public import TruthMines.Core.InformationTheory.Quantum.Stabilizer.BinaryWeyl
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.ZMod.Basic

/-!
# Stabilizer preparation with unrestricted local processing

A unitary on a finite but unbounded number of qubits is specified with a
backward cone for each retained output. The resource is an arbitrary
stabilizer on the full input. Discard all but the specified outputs.
No hypothesis bounds the sizes of the input cones. We count the number
of retained outputs reachable from a cone, and the number of different
cones of Hamiltonian terms. The latter can stay bounded even as the
number and size of the tests increase.

The application is to local channels on an arbitrary shared stabilizer,
followed by a shallow quantum circuit. The protected sector assumption
comes from Wei, Han, Li and Liu, arXiv:2609.40220v1, Theorem 19.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical

abbrev Label (n : ℕ) := TruthMines.Core.InformationTheory.Quantum.BinaryWeyl.Word n
abbrev Input (n : ℕ) := TruthMines.Core.InformationTheory.Quantum.BinaryWeyl.Vec n
abbrev Vec (Ω : Type) [Fintype Ω] := EuclideanSpace ℂ Ω
abbrev Op (Ω : Type) [Fintype Ω] := Module.End ℂ (Vec Ω)
abbrev Sector (ρ ν : Type) := (Fin 3 × ρ) ⊕ ν
abbrev Wires (n : ℕ) := Finset (Fin n)

variable {Ω Λ ρ ν : Type} [Fintype Ω] [Fintype Λ] [Fintype ρ] [Fintype ν]
variable {n m : ℕ}

/-- Real diagonal operator in joint spectral coordinates. -/
def diag (h : Ω → ℝ) : Op Ω where
  toFun v := WithLp.toLp 2 fun x => (h x : ℂ) * v x
  map_add' v w := by
    apply PiLp.ext
    exact fun x => mul_add _ _ _
  map_smul' c v := by
    apply PiLp.ext
    exact fun x => mul_left_comm _ _ _

def energy (A : Op Ω) (v : Vec Ω) : ℝ := (⟪v, A v⟫_ℂ).re

def through (U : Vec Ω ≃ₗᵢ[ℂ] Vec Λ) (A : Op Ω) : Op Λ :=
  U.toLinearEquiv.toLinearMap.comp (A.comp U.symm.toLinearEquiv.toLinearMap)

/-- Binary shift and phase must both vanish off S. -/
def supported (S : Wires n) : Set (Label n) :=
  {p | ∀ j, j ∉ S → p.1 j = 0 ∧ p.2 j = 0}

/-- All operators on the stated qubits, tensored with identity elsewhere. -/
def onWires (S : Wires n) : Submodule ℂ (TruthMines.Core.InformationTheory.Quantum.BinaryWeyl.Op n) :=
  Submodule.span ℂ (TruthMines.Core.InformationTheory.Quantum.BinaryWeyl.pauli '' supported S)

def cone (R : Fin n → Wires n) (S : Wires n) : Wires n := S.biUnion R

/-- The Heisenberg action on any retained set S has the indicated support. -/
def Causal (U : Input n ≃ₗᵢ[ℂ] Input n) (O : Wires n) (R : Fin n → Wires n) : Prop :=
  ∀ S ⊆ O, ∀ A ∈ onWires S, through U.symm A ∈ onWires (cone R S)

/-- Other retained outputs whose backward cones meet the input set C. -/
def reach (O : Wires n) (R : Fin n → Wires n) (C : Wires n) : Wires n :=
  O.filter fun j => ¬Disjoint C (R j)

def countCones (R : Fin n → Wires n) (S : Fin m → Wires n) : ℕ :=
  (univ.image fun i => cone R (S i)).card

def incidence (S : Fin m → Wires n) (j : Fin n) : ℕ :=
  (univ.filter fun i => j ∈ S i).card

/-- Embed one logical component. -/
def copy (a : Fin 3) (v : Vec ρ) : Vec (Sector ρ ν) :=
  WithLp.toLp 2 (Sum.elim (fun p => if p.1 = a then v p.2 else 0) (fun _ => 0))

/-- A retained operator may act arbitrarily on discarded qubits.
On the retained outputs outside S it must commute with all single-site Paulis. -/
def actsWithin (O S : Wires n) (A : TruthMines.Core.InformationTheory.Quantum.BinaryWeyl.Op n) : Prop :=
  ∀ j ∈ O, j ∉ S → ∀ p ∈ supported {j}, Commute A (TruthMines.Core.InformationTheory.Quantum.BinaryWeyl.pauli p)

/-- The spectral basis V is common to all effects. Its left summand carries a
protected trit for every operator acting on at most r retained outputs. The
other factor can include arbitrarily many discarded qubits. -/
def Protection (V : Input n ≃ₗᵢ[ℂ] Vec (Sector ρ ν)) (O : Wires n) (r : ℕ) : Prop :=
  ∀ S ⊆ O, S.card ≤ r → ∀ A, actsWithin O S A →
    ∀ (a c : Fin 3) (v w : Vec ρ),
    ⟪copy a v, through V A (copy c w)⟫_ℂ =
      if a = c then ⟪copy 0 v, through V A (copy 0 w)⟫_ℂ else 0

/-- A finite energy obstruction in terms of the number of distinct input cones
and the maximum number of retained outputs reached from any of them. -/
def Claim.obstruction : Prop :=
  ∀ (ρ ν : Type) [Fintype ρ] [Fintype ν] (n m r Δ : ℕ)
    (O : Wires n) (R : Fin n → Wires n) (S : Fin m → Wires n)
    (U : Input n ≃ₗᵢ[ℂ] Input n) (V : Input n ≃ₗᵢ[ℂ] Vec (Sector ρ ν))
    (h : Fin m → Sector ρ ν → ℝ) (b δ : ℝ),
    0 < m → 0 < r → 0 < Δ → 0 < δ →
    (∀ i x, h i x ∈ Set.Icc (0 : ℝ) 1) →
    (∀ i, S i ⊆ O) → (∀ i, through V.symm (diag (h i)) ∈ onWires (S i)) →
    (∀ j ∈ O, incidence S j ≤ Δ) → Causal U O R →
    (∀ i, (reach O R (cone R (S i))).card ≤ r) →
    Protection V O r → (∀ x : ν, b * m ≤ ∑ i, h i (.inr x)) →
    (let g := (r : ℝ) * Δ
     let K := 64 * Real.sqrt (g * m)
     K ≤ δ * m ∧
       (countCones R S : ℝ) * Real.exp (-Real.exp ((δ * m - g) / K - 8)) ≤ 1/32) →
    ∀ v, StabilizerEnergy.Stabilizer v →
      (b - δ) * m < energy (diag (fun x => ∑ i, h i x)) (V (U v))

end TruthMines.Results.StabilizerBarrier
