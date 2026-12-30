module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Decoder

/-!
# Collapse at arbitrary and independently chosen filter scales

Pair each propagation test with one output site. For example, use the
vertex itself and a random endpoint of each edge. On a regular graph
this gives exactly the uniform output measure. The decoder rows for each
two public symbols must be related on the open incoming wires.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α]

/-- The two selected reports are exchanged, all other patterns are
in a third class that is invariant as a set. -/
def distinguish {s : ℕ} (u v : Fin s) (x : Fin s) : ℕ :=
  if x = u then 0 else if x = v then 2 else 1

structure Contact (α : Type) where
  symbols : ℕ
  word : α → Fin symbols
  pass : Finset (Fin symbols)
  tilt : Fin symbols → ℂ
  prop : Op α
  boundary : Op α
  clean : α → Bool
  relative : ℝ

/-- An edge may have other invertible filters on the neighbor and on
the checked transmission. They are absorbed into the boundary projector's
kernel before application of the chosen vertex's filter. -/
def Contact.valid (D : Contact α) : Prop :=
  D.prop.IsHermitian ∧ D.prop * D.prop = D.prop ∧
  D.boundary.IsHermitian ∧ D.boundary * D.boundary = D.boundary ∧
  0 < D.relative ∧ (∀ j, D.tilt j ≠ 0) ∧
  (∀ v, D.prop *ᵥ v = 0 ↔ ∃ u, D.boundary *ᵥ u = 0 ∧
     v = fun x => D.tilt (D.word x) * vertexFilter D.clean D.relative u x) ∧
  ∀ y z, y ≠ z →
    let w := fun x => distinguish y z (D.word x)
    terminalChart D.boundary w 2 id ∧
    terminalChart D.boundary w 2 (keepClean D.clean)

/-- This is an elementary check on a table of output weights, independent
of the physical propagation and output projectors. -/
def Contact.small (D : Contact α) (ε : ℝ) : Prop :=
  (∑ j ∈ D.pass, ‖D.tilt j‖^2) ≤ ε^2 * ∑ j, ‖D.tilt j‖^2

def Contact.output (D : Contact α) : Op α := by
  classical
  exact Matrix.diagonal fun x => if D.word x ∈ D.pass then 0 else 1

def paired {m : ℕ} (C : Fin m → Contact α) (p : Fin m → ℝ) : Op α :=
  ∑ i, ((p i / 2 : ℝ) : ℂ) • ((C i).prop + (C i).output)

def Contact.accepts (D : Contact α) (x : α) : Prop := D.word x ∈ D.pass

/-- Every physical energy is at least (1-ε)/2. One computational vector
costs at most 1/2. The two bounds hold on every instance separately. -/
def Claim.report_collapse : Prop :=
  ∀ (α : Type) [Fintype α] (m : ℕ) (C : Fin m → Contact α) (p : Fin m → ℝ) (ε : ℝ),
    0 < ε → (∀ i, (C i).valid ∧ (C i).small ε) →
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∃ x, ∀ i, (C i).accepts x) →
    (∀ v, (1-ε)/2 * vectorNormSq v ≤ energy (paired C p) v) ∧
      ∃ u, vectorNormSq u = 1 ∧ energy (paired C p) u ≤ 1/2

/-- At least 2k binary reports per site. An OR check accepts one word
and the output tilt favors all other words at least as much. -/
def Contact.many (D : Contact α) (k : ℕ) : Prop :=
  2^(2*k) ≤ D.symbols ∧ ∃ y, D.pass = {y} ∧ ∀ z, ‖D.tilt y‖ ≤ ‖D.tilt z‖

/-- Arbitrary two physical spaces, terms, filter weights and program
sizes. No common choice of parameters on the two promise sides is needed. -/
def Claim.or_collapse : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] (m n k : ℕ)
    (Y : Fin m → Contact α) (N : Fin n → Contact β) (p : Fin m → ℝ) (q : Fin n → ℝ),
    (∀ i, (Y i).valid ∧ (Y i).many k) →
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∀ i, (N i).prop.IsHermitian ∧ (N i).prop * (N i).prop = (N i).prop) →
    (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 → (∃ x, ∀ i, (N i).accepts x) →
    ∀ v, vectorNormSq v = 1 → ∃ u, vectorNormSq u = 1 ∧
      energy (paired N q) u ≤ energy (paired Y p) v + 1 / (2:ℝ)^(k+1)

end
end TruthMines.Results.DistributedReadoutBarrier
