module

public import TruthMines.Results.StabilizerBarrier.Statement

/-!
# Bookkeeping in the common spectral coordinates

These are proof objects. The Pauli basis, stabilizer input and
neighborhoods are constructed from the physical data of the claim.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical

variable {Ω ρ ν : Type} [Fintype Ω] [Fintype ρ] [Fintype ν]
variable {l m : ℕ}

structure Frame (Ω : Type) [Fintype Ω] (l : ℕ) where
  W : Label l → Op Ω
  symmetric : ∀ a, (W a).IsSymmetric
  involution : ∀ a, W a * W a = 1
  signs : ∀ a b, Commute (W a) (W b) ∨ W a * W b = -(W b * W a)
  link : ∀ {x y : Vec Ω}, x ≠ 0 → y ≠ 0 → ∃ b, ⟪x,W b y⟫_ℂ ≠ 0

def Seed (F : Frame Ω l) (v : Vec Ω) : Prop :=
  ‖v‖ = 1 ∧ ∀ a, ⟪v, F.W a v⟫_ℂ = 0 ∨ F.W a v = v ∨ F.W a v = -v

structure Model (Ω : Type) [Fintype Ω] (l m : ℕ) where
  frame : Frame Ω l
  h : Fin m → Ω → ℝ
  effect : ∀ i x, h i x ∈ Set.Icc (0 : ℝ) 1
  block : Fin m → Set (Label l)
  local_term : ∀ i, diag (h i) ∈ Submodule.span ℂ (frame.W '' block i)
  active : Label l → Finset (Fin m)
  comm : ∀ a i, i ∉ active a → Commute (frame.W a) (diag (h i))

namespace Model

variable (M : Model Ω l m)

def total (x : Ω) : ℝ := ∑ i, M.h i x

def Local (g : ℕ) : Prop := ∀ i a, a ∈ M.block i → (M.active a).card ≤ g

end Model

def Protected (M : Model (Sector ρ ν) l m) (b : ℝ) : Prop :=
  (∀ x : ν, b * m ≤ M.total (.inr x)) ∧
  ∀ i p, p ∈ M.block i → ∀ (a c : Fin 3) (v w : Vec ρ),
    ⟪copy a v, M.frame.W p (copy c w)⟫_ℂ =
      if a = c then ⟪copy 0 v, M.frame.W p (copy 0 w)⟫_ℂ else 0

end TruthMines.Results.StabilizerBarrier
