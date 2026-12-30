module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Scales

/-!
# A physical change of basis for two redundant outgoing packets

At a parity row the raw isometry W b depends on one sign b. The two
distinguished outgoing return packets have code projectors diagonal in
the free index β. A flip at either port trades the sign for a change of
free variables when the Bell links are contracted. The edge checking that
port may forbid its flip. Its transmission Choi columns give a flat
marginal on the checked system even after dressing the opposite endpoint.

The same explicit unitary works simultaneously for every positive
filter weight and every physical vector. No restriction to a sum of
histories and no common scale across the players are used.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

structure ChangeRow (α β : Type) where
  W : Bool → Matrix α β ℂ
  P : Op α
  Z : Op α
  marked : Bool → β → Bool
  flip : Bool → β → β

/-- Raw identities before all filters. The boundary index includes the
other players. The sign is changed by either of two reversible operations
at the ports. These need only intertwine the fully contracted tensor. -/
structure ChangeRow.valid (R : ChangeRow α β) : Prop where
  project : R.P.IsHermitian
  idem : R.P * R.P = R.P
  phase : R.Z.IsHermitian
  square : R.Z * R.Z = 1
  disjoint : R.P * R.Z = R.Z * R.P
  gram : ∀ b c, (R.W b)ᴴ * R.W c = if b = c then 1 else 0
  fair : ∀ b c, (R.W b)ᴴ * (R.Z * R.W c) = 0
  twice : ∀ p, Function.Involutive (R.flip p)
  flags : ∀ p q j, R.marked q (R.flip p j) = R.marked q j
  code : ∀ b p x j, R.marked p j = false → (R.P * R.W b) x j = 0
  parity : ∀ p x j, (R.P * R.W true) x (R.flip p j) = (R.P * R.W false) x j

/-- Use the first available marked port. Omit the tested one if any. -/
def ChangeRow.choose (R : ChangeRow α β) (i : Option Bool) (j : β) : β :=
  if R.marked false j ∧ i ≠ some false then R.flip false j
  else if R.marked true j ∧ i ≠ some true then R.flip true j else j

def ChangeRow.route (R : ChangeRow α β) (i : Option Bool) : Op β :=
  Matrix.of fun a b => if a = R.choose i b then 1 else 0

/-- The exceptional subspace is the code on the checked outgoing port. -/
def ChangeRow.rare (R : ChangeRow α β) (i : Option Bool) : β → Bool :=
  match i with
  | none => fun _ => false
  | some p => R.marked p

def ChangeRow.difference (R : ChangeRow α β) : Matrix α β ℂ :=
  R.W false - R.W true * R.route none

/-- Two orthogonal reflections split by the readout phase. -/
def ChangeRow.unitary (R : ChangeRow α β) : Op α :=
  let D := R.difference
  1 - (D * Dᴴ + R.Z * (D * Dᴴ) * R.Z)

def ChangeRow.tilted (R : ChangeRow α β) (s t : ℂ) (b : Bool) : Matrix α β ℂ :=
  s • R.W b + t • (R.Z * R.W b)

/-- Kernel filter. The readout multiplier is normalized up to a harmless
common scalar. Its values on the two report symbols are s+t and s-t. -/
def ChangeRow.dressed (R : ChangeRow α β) (ρ s t : ℂ) (b : Bool) : Matrix α β ℂ :=
  ρ • R.tilted s t b + (1-ρ) • (R.P * R.tilted s t b)

/-- The same free boundary condition K is imposed for both signs.
It may include arbitrary restrictions and filters at the other endpoint.
The omitted-port operation must preserve K. -/
def ChangeRow.parent (R : ChangeRow α β) (L M : Op α) (δ : ℝ) : Prop :=
  L.IsHermitian ∧ L * L = L ∧ M.IsHermitian ∧ M * M = M ∧
    ∃ (i : Option Bool) (K : (β → ℂ) → Prop) (ρ s t : ℂ),
      ρ ≠ 0 ∧ star s * s + star t * t = 1 ∧
      (∀ x, K x → K (R.route i *ᵥ x)) ∧
      (∀ x, K x → 8 * sector (R.rare i) x ≤ δ^2 * vectorNormSq x) ∧
      (∀ v, L *ᵥ v = 0 ↔ ∃ x, K x ∧ v = R.dressed ρ s t false *ᵥ x) ∧
      (∀ v, M *ᵥ v = 0 ↔ ∃ x, K x ∧ v = R.dressed ρ s t true *ᵥ x)

/-- Unchanged terms away from this row, or a function of its report bit. -/
def ChangeRow.passive (R : ChangeRow α β) (L : Op α) : Prop :=
  (∃ s t : ℂ, L = s • (1 : Op α) + t • R.Z) ∨
    L.IsHermitian ∧ L * R.Z = R.Z * L ∧
      ∃ A : Op β, A.IsHermitian ∧ A * R.route none = R.route none * A ∧
        ∀ b, L * R.W b = R.W b * A

def ChangeRow.relates (R : ChangeRow α β) (L M : Op α) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ (R.parent L M δ ∨ (L = M ∧ R.passive L))

/-- The explicit reflection approximately intertwines every term, even
for programs that change the weights from term to term. -/
def Claim.packet_gauge : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (R : ChangeRow α β), R.valid →
    let U := R.unitary
    U.IsHermitian ∧ U * U = 1 ∧ U * R.P = R.P ∧ U * R.Z = R.Z * U ∧
    U * R.W false = R.W true * R.route none ∧
    ∀ (L M : Op α) (δ : ℝ), R.relates L M δ → ∀ v,
      |energy M (U *ᵥ v) - energy L v| ≤ δ * vectorNormSq v

end
end TruthMines.Results.DistributedReadoutBarrier
