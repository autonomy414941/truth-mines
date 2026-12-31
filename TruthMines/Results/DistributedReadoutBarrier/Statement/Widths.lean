module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Scales

/-!
# A fixed family of packet widths against arbitrary constant thresholds

Take r disjoint components, with a common per-label filter and a common
group width (local identity gates can equalize the widths). Each component
may use a different number of transmitted wires. Its low-scale parameter
is τ, its high-scale parameter is μ. Well-spaced widths leave at most one
component where neither estimate applies. Both input and output averages
have one physical factor per component.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {r m : ℕ}

structure Dressed (α : Type) where
  raw : Op α
  phys : Op α
  left : α → Bool
  right : α → Bool

def optionalChart (G : Op α) (s : α → Bool) (μ : ℝ) : Prop :=
  (∀ p, s p = false) ∨ openChart G s μ

/-- An output test can have two inactive factors, a vertex test one. The
constant scaling of a disabled factor is immaterial for a kernel. -/
def Dressed.valid (C : Dressed α) (ρ μ : ℝ) : Prop :=
  C.raw.IsHermitian ∧ C.raw * C.raw = C.raw ∧
  C.phys.IsHermitian ∧ C.phys * C.phys = C.phys ∧
  (∀ v, C.phys *ᵥ v = 0 ↔ ∃ u, C.raw *ᵥ u = 0 ∧ v = attenuation ρ C.left C.right u) ∧
  optionalChart C.raw C.left μ ∧ optionalChart C.raw C.right μ ∧
    optionalChart C.raw (both C.left C.right) (μ^2)

/-- A single raw change of coordinates for *all* terms in this component.
For sign changes this can act on the raw parity-target initializations. -/
def rawMatch [DecidableEq α] (N Y : Fin m → Dressed α) : Prop :=
  ∃ U : Op α, Uᴴ * U = 1 ∧ ∀ a, (N a).raw * U = U * (Y a).raw

def physical (C : Fin m → Dressed α) (w : Fin m → ℝ) : Op α :=
  ∑ a, (w a : ℂ) • (C a).phys

def assembled [DecidableEq α] (H : Fin r → Op α) : Op (Fin r → α) :=
  ∑ i, (((r : ℝ)⁻¹ : ℝ) : ℂ) •
    inflate (Equiv.piSplitAt i (fun _ : Fin r => α)) (H i)

def separated (d : ℕ) (τ μ : Fin r → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ 6 * ε ≤ 1 ∧
  (∀ i, 0 ≤ τ i ∧ 0 ≤ μ i ∧ μ i ≤ ε^2) ∧
  ∀ i j, i < j → (d+1 : ℝ) * τ j * μ i ≤ ε^3

/-- Explicit message length for component i. -/
def widthAt (r : ℕ) (i : Fin r) : ℕ := 48 * r * 4^i.val

def occupied (r L : ℕ) (i : Fin r) : ℝ :=
  ((2 : ℝ)^((widthAt r i - 1) * L))⁻¹

def chartRatio (d r L : ℕ) (i : Fin r) : ℝ :=
  (2 : ℝ)^(2 * (widthAt r i + 1) * L) / (d+1 : ℝ)

end
end TruthMines.Results.DistributedReadoutBarrier
