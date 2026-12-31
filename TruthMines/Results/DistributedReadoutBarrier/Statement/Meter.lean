module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Sign

/-!
# Signed nondemolition readout on a distributed graph

Split a raw isometry into its normalized report slices B. Signs are
initialized in tested registers and distinguish two orthogonal programs.
P is the full Bell projection of this player. In a port basis, unchanged
and negated columns of P B are separated by d port changes. Each test
can restrict a set F of ports. The other ports are freely available.

All normalized multipliers of the report slices are allowed. The estimate
is independent of the number of reports and of all filter condition
numbers. It controls arbitrary vectors on the full physical system.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

structure Meter (α β : Type) where
  symbols : ℕ
  B : Bool → Fin symbols → Matrix α β ℂ
  P : Op α
  ports : SignedPorts β

/-- Each sign has orthonormal columns separately at each report.
Positive and negative columns agree or differ by a sign after the
clean contraction. Other columns vanish in that contraction. -/
structure Meter.valid (M : Meter α β) : Prop where
  dist : M.ports.valid
  project : M.P.IsHermitian
  idem : M.P * M.P = M.P
  gram : ∀ b c y z, (M.B b y)ᴴ * M.B c z =
    if b = c ∧ y = z then 1 else 0
  span : ∀ y a x,
    (x ∈ M.ports.plus ∧ (M.P * M.B true y) a x = (M.P * M.B false y) a x) ∨
    (x ∈ M.ports.minus ∧ (M.P * M.B true y) a x = -(M.P * M.B false y) a x) ∨
    ((M.P * M.B true y) a x = 0 ∧ (M.P * M.B false y) a x = 0)

def Meter.raw (M : Meter α β) (z : Fin M.symbols → ℂ) (b : Bool) : Matrix α β ℂ :=
  ∑ y, z y • M.B b y

def Meter.dress (M : Meter α β) (ρ : ℂ) (z : Fin M.symbols → ℂ) (b : Bool) :
    Matrix α β ℂ :=
  ρ • M.raw z b + (1-ρ) • (M.P * M.raw z b)

/-- The same free subspace K remains on either side of the change.
Any diagonal operation on the unchecked port coordinates preserves K. -/
def Meter.active (M : Meter α β) (G H : Op α) (cost : ℝ) : Prop :=
  G.IsHermitian ∧ G * G = G ∧ H.IsHermitian ∧ H * H = H ∧
  ∃ (F : Finset (Fin M.ports.count)) (K : (β → ℂ) → Prop)
    (ρ : ℂ) (z : Fin M.symbols → ℂ),
    F.card < M.ports.d ∧ Real.sqrt 2 * (Real.pi * F.card / M.ports.d) ≤ cost ∧
    ρ ≠ 0 ∧ (∑ y, star (z y) * z y) = 1 ∧
    (∀ f, M.ports.ignores F f → ∀ x, K x → K (Matrix.diagonal f *ᵥ x)) ∧
    (∀ v, G *ᵥ v = 0 ↔ ∃ x, K x ∧ v = M.dress ρ z false *ᵥ x) ∧
    (∀ v, H *ᵥ v = 0 ↔ ∃ x, K x ∧ v = M.dress ρ z true *ᵥ x)

/-- Terms on spectators and arbitrary diagonal report tests. -/
def Meter.passive (M : Meter α β) (G : Op α) : Prop :=
  G.IsHermitian ∧ ∀ y, ∃ A : Op β,
    A.IsHermitian ∧ (∀ f, M.ports.ignores ∅ f → A * Matrix.diagonal f = Matrix.diagonal f * A) ∧
    ∀ b, G * M.B b y = M.B b y * A

def Meter.relates (M : Meter α β) (G H : Op α) (cost : ℝ) : Prop :=
  0 ≤ cost ∧ (M.active G H cost ∨ (G = H ∧ M.passive G))

def meterStep {m : ℕ} (Y N : Fin m → Op α) (cost : Fin m → ℝ) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (M : Meter α β),
    M.valid ∧ ∀ i, M.relates (Y i) (N i) (cost i)

end
end TruthMines.Results.DistributedReadoutBarrier
