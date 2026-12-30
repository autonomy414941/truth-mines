module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Meter

/-!
# Nondemolition decoding from an erasure-correcting inverse decoder

Each sender port can contribute a different number of basis states to a
block, including dimension one for an absent sender. A report is copied
after decoding and the decoder is reversed. The returned Bell pair
indices are evaluated in local operator bases containing identity and
traceless matrices. The physical condition on the clean contraction is
a sum over all remaining internal boundary indices, with arbitrary
complex coefficients and arbitrary operators on the held shares.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {p : ℕ} {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

structure ShareCode (p : ℕ) where
  held : ℕ
  size : Fin p → ℕ
  work : ℕ
  decoderInv : Matrix (Fin held × ((i : Fin p) → Fin (size i))) (Bool × Fin work) ℂ

abbrev ShareCode.Ext (C : ShareCode p) := (i : Fin p) → Fin (C.size i)
abbrev ShareCode.Data (C : ShareCode p) := Fin C.held × C.Ext
abbrev ShareCode.Legs (C : ShareCode p) := (i : Fin p) → Op (Fin (C.size i))

def ShareCode.tensor (C : ShareCode p) (A : Op (Fin C.held)) (E : C.Legs) : Op C.Data :=
  Matrix.of fun x y => A x.1 y.1 * ∏ i, E i (x.2 i) (y.2 i)

def ShareCode.whereActive (C : ShareCode p) (E : C.Legs) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter fun i => E i ≠ 1

def ShareCode.compressed (C : ShareCode p) (A : Op (Fin C.held)) (E : C.Legs) :
    Op (Bool × Fin C.work) :=
  C.decoderInvᴴ * C.tensor A E * C.decoderInv

/-- The contraction coefficient of the decoded outcome projector, before
inserting a sign. -/
def ShareCode.response (C : ShareCode p) (A : Op (Fin C.held)) (E : C.Legs) (b : Bool) : ℂ :=
  ∑ t, C.compressed A E (b,t) (b,t)

/-- Knill-Laflamme condition in each syndrome sector, for all operators
on the held input and fewer than d other ports. -/
def ShareCode.corrects (C : ShareCode p) (d : ℕ) : Prop :=
  C.decoderInvᴴ * C.decoderInv = 1 ∧ C.decoderInv * C.decoderInvᴴ = 1 ∧
  ∀ (A : Op (Fin C.held)) (E : C.Legs), (C.whereActive E).card < d →
    ∀ t : Fin C.work, ∃ c : ℂ, ∀ a b : Bool,
      C.compressed A E (a,t) (b,t) = if a = b then c else 0

def ShareCode.traceless (C : ShareCode p) (E : C.Legs) : Prop :=
  ∀ i, E i = 1 ∨ Matrix.trace (E i) = 0

/-- All nonconstant low-weight product coefficients of either report
projector vanish. At nonzero weights the two coefficients are negatives. -/
def Claim.decoder_modes : Prop :=
  ∀ (p d : ℕ) (C : ShareCode p), C.corrects d →
    ∀ (A : Op (Fin C.held)) (E : C.Legs), C.traceless E →
    ∀ b, ((C.whereActive E).card < d → C.response A E (!b) = C.response A E b) ∧
      (0 < (C.whereActive E).card → C.response A E (!b) = - C.response A E b) ∧
      (0 < (C.whereActive E).card → (C.whereActive E).card < d → C.response A E b = 0)

structure CodedMeter (α β : Type) where
  ports : ℕ
  d : ℕ
  blocks : ℕ
  code : Fin blocks → ShareCode ports
  label : β → Fin ports → ℕ
  basis : (j : Fin blocks) → (i : Fin ports) → ℕ → Op (Fin ((code j).size i))
  symbols : ℕ
  report : Fin symbols → Fin blocks → Bool
  B : Bool → Fin symbols → Matrix α β ℂ
  P : Op α

def CodedMeter.legs (M : CodedMeter α β) (x : β) (j : Fin M.blocks) : (M.code j).Legs :=
  fun i => M.basis j i (M.label x i)

def CodedMeter.weight (M : CodedMeter α β) (x : β) (j : Fin M.blocks) : ℕ :=
  ((M.code j).whereActive (M.legs x j)).card

def CodedMeter.character (M : CodedMeter α β) (x : β) : ℂ :=
  ∏ j, if M.weight x j = 0 then 1 else (-1 : ℂ)

def CodedMeter.side (M : CodedMeter α β) (c : ℂ) : Finset β := by
  classical
  exact Finset.univ.filter fun x =>
    M.character x = c ∧ ∀ j, M.weight x j = 0 ∨ M.d ≤ M.weight x j

def CodedMeter.system (M : CodedMeter α β) : Meter α β :=
  ⟨M.symbols, M.B, M.P, ⟨M.ports, M.label, M.d, M.side 1, M.side (-1)⟩⟩

/-- Only the reports whose signs change are listed in blocks. The
other tested and untested registers are absorbed into the coefficients.
Both sides use exactly the same boundary tensors and coefficients. -/
structure CodedMeter.valid (M : CodedMeter α β) : Prop where
  pos : 0 < M.d
  erasure : ∀ j, (M.code j).corrects M.d
  basis_ok : ∀ j x, (M.code j).traceless (M.legs x j)
  project : M.P.IsHermitian
  idem : M.P * M.P = M.P
  gram : ∀ b c y z, (M.B b y)ᴴ * M.B c z = if b = c ∧ y = z then 1 else 0
  contract : ∀ y a x, ∃ (r : ℕ) (w : Fin r → ℂ)
      (A : Fin r → (j : Fin M.blocks) → Op (Fin (M.code j).held)),
    ∀ b : Bool, (M.P * M.B b y) a x =
      ∑ u, w u * ∏ j, (M.code j).response (A u j) (M.legs x j)
        (if b then !(M.report y j) else M.report y j)

def codedStep {m : ℕ} (Y N : Fin m → Op α) (cost : Fin m → ℝ) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (M : CodedMeter α β),
    M.valid ∧ ∀ i, M.system.relates (Y i) (N i) (cost i)

/-- A single change of basis compares every physical spectrum. The proof
derives sign separation from the code, including arbitrary simultaneous
reports with the same sender and arbitrary nonzero filter scales. -/
def Claim.coded_returns : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (r m : ℕ) (H : ℕ → Fin m → Op α)
    (cost : ℕ → Fin m → ℝ) (ε : ℝ),
    (∀ j < r, codedStep (H j) (H (j+1)) (cost j)) →
    (∀ i, ∑ j ∈ Finset.range r, cost j i ≤ ε) →
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i v, |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤ ε * vectorNormSq v) ∧
      ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∀ v, |energy (program (H r) p) (U *ᵥ v) - energy (program (H 0) p) v| ≤
          ε * vectorNormSq v

end
end TruthMines.Results.DistributedReadoutBarrier
