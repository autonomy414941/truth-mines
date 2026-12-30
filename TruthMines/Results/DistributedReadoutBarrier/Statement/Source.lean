module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Interlace

/-!
# Programs distributed on protected outputs

A program bit can be used before distribution, with arbitrary subsequent
operations, including decoders keeping their outputs. Erasure is a
condition on the fully contracted tensors. The tested operators on the
free boundary can access one port and all spectators. The conclusion
compares every physical vector at the actual test energies.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section



variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

structure Frame (α β : Type) where
  symbols : ℕ
  B : Bool → Fin symbols → Matrix α β ℂ
  P : Op α

structure Frame.valid (M : Frame α β) : Prop where
  project : M.P.IsHermitian
  idem : M.P * M.P = M.P
  gram : ∀ b c y z, (M.B b y)ᴴ * M.B c z = if b = c ∧ y = z then 1 else 0

def Frame.raw (M : Frame α β) (z : Fin M.symbols → ℂ) (b : Bool) : Matrix α β ℂ :=
  ∑ y, z y • M.B b y

def Frame.dress (M : Frame α β) (ρ : ℂ) (z : Fin M.symbols → ℂ) (b : Bool) :
    Matrix α β ℂ :=
  ρ • M.raw z b + (1-ρ) • (M.P * M.raw z b)

/-- Operators supported on the specified ports together with the
spectator systems. Commutativity is not required. -/
structure PortTests (β : Type) [Fintype β] [DecidableEq β] where
  n : ℕ
  seen : Finset (Fin n) → Set (Op β)
  incl : Monotone seen
  one : ∀ S, 1 ∈ seen S
  mul : ∀ S, ∀ A ∈ seen S, ∀ B ∈ seen S, A * B ∈ seen S

def Frame.plus (M : Frame α β) (y : Fin M.symbols) : Matrix α β ℂ :=
  M.P * M.B false y + M.P * M.B true y

def Frame.minus (M : Frame α β) (y : Fin M.symbols) : Matrix α β ℂ :=
  M.P * M.B false y - M.P * M.B true y

/-- In the encoded construction, the adjoints land in the conjugate
plus and minus logical sectors, respectively. Erasure of q ports
makes these cross terms zero. -/
def Frame.privateOn (M : Frame α β) (E : PortTests β) (q : ℕ) : Prop :=
  M.valid ∧ ∀ S : Finset (Fin E.n), S.card ≤ q → ∀ A ∈ E.seen S,
    ∀ y z, M.plus y * A * (M.minus z)ᴴ = 0

def Frame.parent (M : Frame α β) (E : PortTests β) (G H : Op α) : Prop :=
  G.IsHermitian ∧ G * G = G ∧ H.IsHermitian ∧ H * H = H ∧
  ∃ (F : Finset (Fin E.n)) (A : Op β) (ρ : ℂ) (z : Fin M.symbols → ℂ),
    F.card ≤ 1 ∧ A.IsHermitian ∧ A ∈ E.seen F ∧ ρ ≠ 0 ∧ (∑ y, star (z y) * z y) = 1 ∧
    (∀ v, G *ᵥ v = 0 ↔ ∃ x, A *ᵥ x = 0 ∧ v = M.dress ρ z false *ᵥ x) ∧
    (∀ v, H *ᵥ v = 0 ↔ ∃ x, A *ᵥ x = 0 ∧ v = M.dress ρ z true *ᵥ x)

def Frame.passive (M : Frame α β) (E : PortTests β) (G : Op α) : Prop :=
  G.IsHermitian ∧ ∀ y, ∃ A : Op β,
    A.IsHermitian ∧ A ∈ E.seen ∅ ∧ ∀ b, G * M.B b y = M.B b y * A

/-- Every change is made at one player and can affect arbitrary
many tests. The same test has at most two changed endpoints. -/
def privateGraph {m : ℕ} (q r : ℕ) (H : ℕ → Fin m → Op α)
    (ends : Fin m → Finset ℕ) : Prop :=
  (∀ a, (ends a).card ≤ 2) ∧ ∀ j < r,
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (M : Frame α β) (E : PortTests β),
      M.privateOn E q ∧ ∀ a,
        (j ∈ ends a ∧ M.parent E (H j a) (H (j+1) a)) ∨
        (H j a = H (j+1) a ∧ M.passive E (H j a))

def localError (q : ℕ) : ℝ := Real.sqrt 2 * chord q

def Claim.private_change : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (q : ℕ) (M : Frame α β) (E : PortTests β), 0 < q → M.privateOn E q →
    ∃ U : Op α, U.IsHermitian ∧ U * U = 1 ∧ U * M.P = M.P ∧
      (∀ G, M.passive E G → G * U = U * G) ∧
      ∀ G H, M.parent E G H → ∀ v,
        |energy H (U *ᵥ v) - energy G v| ≤ localError q * vectorNormSq v

def Claim.private_programs : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (q r m : ℕ) (H : ℕ → Fin m → Op α)
    (ends : Fin m → Finset ℕ), 0 < q → privateGraph q r H ends →
    2 * localError q ≤ Real.sqrt 2 * Real.pi / q ∧
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i v, |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤
        (ends i).card * localError q * vectorNormSq v) ∧
      ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∀ v, |energy (program (H r) p) (U *ᵥ v) - energy (program (H 0) p) v| ≤
          2 * localError q * vectorNormSq v

end
end TruthMines.Results.DistributedReadoutBarrier
