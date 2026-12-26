module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Stabilizer obstruction from threefold protection of a low-energy sector

Use an orthonormal joint eigenbasis of the commuting effects. The qubit
Pauli frame is in that same basis. Thus a change of basis, in particular
an arbitrary terminal unitary, acts on the frame as well as the seed.
Blocks are binary label subspaces. The quantitative criteria use their
dimension and the number of effects changed by an individual word.

The target is a finite sharpening of the protected-sector step in Wei,
Han, Li and Liu, arXiv:2609.40220v1, Proposition 23 and Theorem 15.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical

abbrev Bit := ZMod 2
abbrev Label (l : ℕ) := Fin l → Bit
abbrev Vec (Ω : Type) [Fintype Ω] := EuclideanSpace ℂ Ω
abbrev Op (Ω : Type) [Fintype Ω] := Module.End ℂ (Vec Ω)
abbrev Sector (ρ ν : Type) := (Fin 3 × ρ) ⊕ ν

variable {Ω ρ ν : Type} [Fintype Ω] [Fintype ρ] [Fintype ν]
variable {l m : ℕ}

/-- Hermitian representatives of a binary projective Pauli frame.
Spanning all operators expresses irreducibility. -/
structure Frame (Ω : Type) [Fintype Ω] (l : ℕ) where
  W : Label l → Op Ω
  identity : W 0 = 1
  symmetric : ∀ a, (W a).IsSymmetric
  involution : ∀ a, W a * W a = 1
  combine : ∀ a b, ∃ z : ℂ, z ≠ 0 ∧ W (a+b) = z • (W a * W b)
  signs : ∀ a b, Commute (W a) (W b) ∨ W a * W b = -(W b * W a)
  full : Submodule.span ℂ (Set.range W) = ⊤

/-- Unit seed with the stabilizer Pauli expectation rule. -/
def Seed (F : Frame Ω l) (v : Vec Ω) : Prop :=
  ‖v‖ = 1 ∧ ∀ a, ⟪v, F.W a v⟫_ℂ = 0 ∨ F.W a v = v ∨ F.W a v = -v

/-- A real diagonal operator in the joint spectral coordinates. -/
def diag (h : Ω → ℝ) : Op Ω where
  toFun v := WithLp.toLp 2 fun x => (h x : ℂ) * v x
  map_add' v w := by
    apply PiLp.ext
    exact fun x => mul_add _ _ _
  map_smul' c v := by
    apply PiLp.ext
    exact fun x => mul_left_comm _ _ _

def energy (A : Op Ω) (v : Vec Ω) : ℝ := (⟪v, A v⟫_ℂ).re

/-- The Hamiltonian is a list of diagonal effects. A term need only
belong to its block's linear span. -/
structure Model (Ω : Type) [Fintype Ω] (l m : ℕ) where
  frame : Frame Ω l
  h : Fin m → Ω → ℝ
  effect : ∀ i x, h i x ∈ Set.Icc (0 : ℝ) 1
  block : Fin m → Submodule Bit (Label l)
  local_term : ∀ i, diag (h i) ∈ Submodule.span ℂ (frame.W '' (block i : Set (Label l)))

namespace Model

variable (M : Model Ω l m)

def total (x : Ω) : ℝ := ∑ i, M.h i x

def active (a : Label l) : Finset (Fin m) :=
  univ.filter fun i => ¬Commute (M.frame.W a) (diag (M.h i))

def Local (k g : ℕ) : Prop :=
  (∀ i, Module.finrank Bit (M.block i) ≤ k) ∧
  ∀ i a, a ∈ M.block i → (M.active a).card ≤ g

end Model

/-- Embed one of the three orthogonal copies of the sector. -/
def copy (a : Fin 3) (v : Vec ρ) : Vec (Sector ρ ν) :=
  WithLp.toLp 2 (Sum.elim (fun p => if p.1 = a then v p.2 else 0) (fun _ => 0))

/-- Everything outside the three copies has high energy. Every block
word has identical diagonal compressions and zero off-diagonal blocks.
The inside may be larger than the low-energy band. -/
def Protected (M : Model (Sector ρ ν) l m) (b : ℝ) : Prop :=
  (∀ x : ν, b * m ≤ M.total (.inr x)) ∧
  ∀ i p, p ∈ M.block i → ∀ (a c : Fin 3) (v w : Vec ρ),
    ⟪copy a v, M.frame.W p (copy c w)⟫_ℂ =
      if a = c then ⟪copy 0 v, M.frame.W p (copy 0 w)⟫_ℂ else 0

/-- The first two criteria use concentration in the selected sign space.
The last transfers first failures across a protected energy boundary. It
has a double exponential and costs only a triple logarithmic correction
to half the base-two logarithm of the output size when converted to
depth. For bounded-degree commuting qubit families with bounded locality
one may take k of order 2^D and g of order 4^D at depth D, independently
of the total finite width. -/
def Claim.obstruction : Prop :=
  ∀ (ρ ν : Type) [Fintype ρ] [Fintype ν] (n l m k g : ℕ)
    (M : Model (Sector ρ ν) l m) (b δ : ℝ),
    Fintype.card (Sector ρ ν) = 2^n → 0 < m → 0 < k → 0 < g →
    0 < δ → δ ≤ 1 → M.Local k g → Protected M b →
    ((1 + 2 * (m : ℝ)) * Real.exp (-(δ^2 * m / (128 * g * Real.sqrt (2 * k)))) < 1 ∨
      (∃ t : ℕ, 6 * t * Real.sqrt (g * (m : ℝ)) ≤ δ * m ∧ 1 + 2 * (m : ℝ) < 4^t) ∨
      (64 * Real.sqrt (g * (m : ℝ)) ≤ δ * m ∧
        (m : ℝ) * k * Real.exp (-Real.exp
          ((δ * m - g) / (64 * Real.sqrt (g * (m : ℝ))) - 8)) ≤ 1/32)) →
    ∀ v, Seed M.frame v → (b - δ) * m < energy (diag M.total) v

end TruthMines.Results.StabilizerBarrier
