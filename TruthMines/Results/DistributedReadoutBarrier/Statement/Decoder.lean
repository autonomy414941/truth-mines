module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Readout

/-!
# A separate obstruction from open input legs of terminal decoders

When the receiving Bell pairs are grouped at the edge, a vertex term
can leave the received inputs of its terminal decoder open. A logical
report flip on those inputs pairs the rows of its decoding isometry.
This forces a positive completeness cost even if the other terms and
the source are unrestricted.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α]

/-- o is the output dimension, i the open input dimension, j the remaining
input dimension. The matrices indexed by y have entries U(y;x,h). -/
structure Terminal (o i j : ℕ) where
  count : Fin o → ℕ
  U : Fin o → Fin j → Fin i → ℂ
  flip : Equiv.Perm (Fin o)
  phase : Fin o → ℂ
  A : Op (Fin i)

/-- An open-input isometry sends each decoder row to the row with all
reports complemented, up to phase. No action is allowed on the other inputs. -/
def Terminal.covariant {o i j : ℕ} (T : Terminal o i j) (s : ℕ) : Prop :=
  (∀ v, vectorNormSq (T.A *ᵥ v) = vectorNormSq v) ∧
  (∀ y, T.count y + T.count (T.flip y) = s) ∧ (∀ y, ‖T.phase y‖ = 1) ∧
  ∀ y h, T.U (T.flip y) h = T.phase y • (T.A *ᵥ T.U y h)

/-- Coordinates for an open decoder tensor, including all spectators.
B changes basis without mixing report weights. The kernel boundary state
may be arbitrary on the non-open inputs h and the spectator system z.
The same tensor is used for every boundary state. -/
def terminalChart (G : Op α) (w : α → ℕ) (s : ℕ) (cut : (α → ℂ) → α → ℂ) : Prop :=
  ∃ (o i j t : ℕ) (T : Terminal o i j) (B : Matrix (Fin o × Fin t × Fin i) α ℂ),
    T.covariant s ∧
    (∀ v, vectorNormSq (B *ᵥ v) = vectorNormSq v) ∧
    (∀ p x, B p x ≠ 0 → T.count p.1 = w x) ∧
    ∀ u, G *ᵥ u = 0 → ∃ b : Fin j → Fin t → ℂ,
      ∀ y z x, (B *ᵥ cut u) (y,z,x) = ∑ h, b h z * T.U y h x

def keepClean (p : α → Bool) (u : α → ℂ) : α → ℂ :=
  fun x => if p x then u x else 0

def vertexFilter (p : α → Bool) (r : ℝ) (u : α → ℂ) : α → ℂ :=
  fun x => if p x then u x else (r : ℂ) * u x

def readFilter (w : α → ℕ) (a : ℝ) (u : α → ℂ) : α → ℂ :=
  fun x => (a : ℂ)^(w x) * u x

structure Decoder (α : Type) where
  raw : Op α
  vertex : Op α
  clean : α → Bool
  weight : α → ℕ
  size : ℕ
  threshold : ℕ
  relative : ℝ
  bias : ℝ

/-- One chart for the raw terminal gate tensors, and one after contracting
all internal Bell labels to identity. An OR check has threshold zero. -/
def Decoder.valid (D : Decoder α) : Prop :=
  D.vertex.IsHermitian ∧ D.vertex * D.vertex = D.vertex ∧
  D.raw.IsHermitian ∧ D.raw * D.raw = D.raw ∧
  2 * D.threshold < D.size ∧ 0 < D.relative ∧ 1 ≤ D.bias ∧
  (∀ v, D.vertex *ᵥ v = 0 ↔ ∃ u, D.raw *ᵥ u = 0 ∧
    v = readFilter D.weight D.bias (vertexFilter D.clean D.relative u)) ∧
  terminalChart D.raw D.weight D.size id ∧
  terminalChart D.raw D.weight D.size (keepClean D.clean)

def Decoder.report (D : Decoder α) : Op α := by
  classical
  exact Matrix.diagonal fun x => if D.threshold < D.weight x then 1 else 0

/-- Each part is separately normalized. E can be any edge effect. -/
def decoderHamiltonian {m : ℕ} (D : Fin m → Decoder α) (p : Fin m → ℝ)
    (E : Op α) : Op α :=
  ((1/4 : ℝ) : ℂ) • E + ∑ i, ((p i / 4 : ℝ) : ℂ) •
    ((D i).vertex + (2 : ℂ) • (D i).report)

/-- A completeness obstruction, including arbitrary nonnegative output
tilts favoring rejection and arbitrary positive vertex scales. -/
def Claim.open_decoder : Prop :=
  ∀ (α : Type) [Fintype α] (m : ℕ) (D : Fin m → Decoder α) (p : Fin m → ℝ) (E : Op α),
    (∀ i, (D i).valid) → (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → effect E →
    ∀ v, vectorNormSq v = 1 → (1:ℝ)/16 ≤ energy (decoderHamiltonian D p E) v

end
end TruthMines.Results.DistributedReadoutBarrier
