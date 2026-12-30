module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Gauge

/-!
# Graphs of parity rows with reversible return transmissions

A tested Choi bundle has a maximally mixed first half. The relevant
consequence at the packet boundary is a family of disjoint translates
of the code with equal mass. This holds both on the raw transmission
tensor and after the clean contraction at the receiving host. Unused
basis columns may be left out. With 2k+4 wires for one logical bit there
are 2^(2k+3) full-packet translates.

The number of altered signs is arbitrary. An edge tests at most one sign
row, and can therefore see the exceptional subspace at most once.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Omitted columns have no effect on the count. -/
structure Translates (β : Type) (k : ℕ) where
  label : β → Option (Fin (2^(2*k+3)))
  clean : β → Bool
  scale : ℂ

def Translates.group {k : ℕ} (C : Translates β k) (a : Fin (2^(2*k+3))) (j : β) : Bool :=
  decide (C.label j = some a)

def Translates.filter {k : ℕ} (C : Translates β k) (v : β → ℂ) (j : β) : ℂ :=
  if C.clean j then v j else C.scale * v j

def Translates.flat {k : ℕ} (C : Translates β k) (mark : β → Bool)
    (K : (β → ℂ) → Prop) : Prop :=
  ∀ x, K x → ∃ v, x = C.filter v ∧ ∀ a,
    sector mark v = sector (C.group a) v ∧
    sector (both mark C.clean) v = sector (both (C.group a) C.clean) v

/-- The marked code and its disjoint translates are equally populated
before the opposite filter and in its clean Bell sector. A vertex term
or a term checking neither of the designated packets is exact. -/
def ChangeRow.transmission (R : ChangeRow α β) (L M : Op α) (k j owner : ℕ) : Prop :=
  L.IsHermitian ∧ L * L = L ∧ M.IsHermitian ∧ M * M = M ∧
    ∃ (i : Option Bool) (K : (β → ℂ) → Prop) (ρ s t : ℂ),
      ρ ≠ 0 ∧ star s * s + star t * t = 1 ∧
      (∀ x, K x → K (R.route i *ᵥ x)) ∧
      (i = none ∨ (j = owner ∧ ∃ C : Translates β k, C.flat (R.rare i) K)) ∧
      (∀ v, L *ᵥ v = 0 ↔ ∃ x, K x ∧ v = R.dressed ρ s t false *ᵥ x) ∧
      (∀ v, M *ᵥ v = 0 ↔ ∃ x, K x ∧ v = R.dressed ρ s t true *ᵥ x)

/-- One local sign change at position j. The free boundary dimension
may be different at the next row. The physical space is fixed. -/
def signStep {m : ℕ} (Y N : Fin m → Op α) (k j : ℕ) (owner : Fin m → ℕ) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (R : ChangeRow α β),
    R.valid ∧ ∀ a,
      R.transmission (Y a) (N a) k j (owner a) ∨ (Y a = N a ∧ R.passive (Y a))

def program {m : ℕ} (H : Fin m → Op α) (p : Fin m → ℝ) : Op α :=
  ∑ i, (p i : ℂ) • H i

/-- A single physical unitary works for every state and every weighting
simultaneously, with no growth of the error in the size of the graph.
For any two fixed thresholds a < b, choose k so that 2^(-k) < b-a. -/
def Claim.return_packets : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (r k m : ℕ)
    (H : ℕ → Fin m → Op α) (owner : Fin m → ℕ),
    (∀ j < r, signStep (H j) (H (j+1)) k j owner) →
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i v, |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤
        (1/(2:ℝ)^k) * vectorNormSq v) ∧
      ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∀ v, |energy (program (H r) p) (U *ᵥ v) - energy (program (H 0) p) v| ≤
          (1/(2:ℝ)^k) * vectorNormSq v

end
end TruthMines.Results.DistributedReadoutBarrier
