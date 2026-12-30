module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Source
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Relay

/-!
# Private program transmission and the relay amplifier

A sign exchanges the two logical letters of a protected outgoing
register. All spectator operators are included in erasure testing.
The recipient can run arbitrary gates and keep its decoding work.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section



variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The free space includes spectators. The columns can also index a
basis on a locally held part of the block. For this reason their
common compression may be a general matrix even for A = 1. -/
def Frame.sends (M : Frame α β) (E : PortTests β) (q : ℕ) : Prop :=
  M.valid ∧ ∃ (k : ℕ) (V : Bool → Matrix β (Fin k) ℂ),
    (∀ S : Finset (Fin E.n), S.card ≤ q → ∀ A ∈ E.seen S, ∃ C : Op (Fin k),
      ∀ a b, (V a)ᴴ * A * V b = if a = b then C else 0) ∧
    ∀ y, ∃ L R : Matrix α (Fin k) ℂ, ∀ b : Bool,
      M.P * M.B b y = L * (V b)ᴴ + R * (V (!b))ᴴ

def outgoing {m : ℕ} (q j : ℕ) (Y N : Fin m → Op α) (ends : Fin m → Finset ℕ) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (M : Frame α β) (E : PortTests β),
    M.sends E q ∧ ∀ a,
      (j ∈ ends a ∧ M.parent E (Y a) (N a)) ∨ (Y a = N a ∧ M.passive E (Y a))

def spectrumMatch {m : ℕ} (q : ℕ) (Y N : Fin m → Op α) (ends : Fin m → Finset ℕ) : Prop :=
  2 * localError q ≤ Real.sqrt 2 * Real.pi / q ∧
  ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    (∀ i v, |energy (N i) (U *ᵥ v) - energy (Y i) v| ≤
      (ends i).card * localError q * vectorNormSq v) ∧
    ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∀ v, |energy (program N p) (U *ᵥ v) - energy (program Y p) v| ≤
        2 * localError q * vectorNormSq v) ∧
      (projective Y → projective N → ∀ v, vectorNormSq v = 1 →
        |Real.sqrt (energy (program N p) (U *ᵥ v)) - Real.sqrt (energy (program Y p) v)| ≤
          Real.sqrt 2 * Real.pi / q)

def Claim.outgoing_programs : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (q r m : ℕ) (H : ℕ → Fin m → Op α)
    (ends : Fin m → Finset ℕ), 0 < q → (∀ i, (ends i).card ≤ 2) →
    (∀ j < r, outgoing q j (H j) (H (j+1)) ends) →
    spectrumMatch q (H 0) (H r) ends

open ParityCycle

/-- A row only has to send its protected signed bit. The remainder
of the circuit, including its terminal gates, can keep the block. -/
def outgoingPaths {n m : ℕ} [NeZero n] (q : ℕ)
    (F : Word n → Fin m → Op α) (ends : Fin m → Finset ℕ) : Prop :=
  (∀ a, (ends a).card ≤ 1) ∧
  ∀ (y z : Word n) (i : Fin n) (b : Bool),
    y (i,b) = 0 → z (i,b) = 1 → (∀ p, p ≠ (i,b) → y p = z p) →
    outgoing q i.val (F y) (F z) ends

def Claim.relay_amplifier : Prop :=
  ∀ (n l m D : ℕ) [NeZero n], n = 2*l+1 → m < l → 1 < D → D ≤ m → m ≤ 16*D →
    (∀ (r x : Bits n), reports l (paths l r) x = paths l (residual r x)) ∧
    (∃ u, vectorNormSq u = 1 ∧ energy (input (0 : Bits n)) u = 0 ∧
      energy (input (oneSign n)) u = 1/(n:ℝ) ∧ energy (ideal l (0 : Bits n)) u = 0) ∧
    (∀ v, 0 ≤ energy (input (0 : Bits n)) v ∧ 0 ≤ energy (ideal l (0 : Bits n)) v ∧
      (1/(n:ℝ))*vectorNormSq v ≤ energy (input (oneSign n)) v ∧
      energy (ideal l (oneSign n)) v = vectorNormSq v / 2) ∧
    (∀ (F : FaultSet n m) (r x : Bits n) (z : Word n), (∑ i, r i) = 1 →
      (∀ i ∉ F.affected l D, ∀ b, z (i,b) = reports l (paths l r) x (i,b)) →
      m*n ≤ m*(rejects z + 66*(F.hosts.card+F.rows.card)) + 32*F.links) ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] (k : ℕ)
      (F : Word n → Fin k → Op α) (ends : Fin k → Finset ℕ),
      outgoingPaths (D-1) F ends →
      spectrumMatch (D-1) (F (paths l (0 : Bits n))) (F (paths l (oneSign n))) ends

end
end TruthMines.Results.DistributedReadoutBarrier
