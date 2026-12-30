module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Collapse
public import TruthMines.Core.OperatorTheory.ManyBody.Detectability.WindowKernels

/-!
# Actual filtered Choi projectors with open incoming wires

A selected full terminal decoder U has a normalized Choi vector. Its input
legs are split into i open and h other dimensions. The remaining raw
acceptance projector R can check arbitrary gate tensors, transmission Choi
states and initializations. The inverse local filters may act jointly on
the h input and all other dimensions, leaving the i inputs and the terminal
outputs alone. A final diagonal tilt on reports is allowed.

No spectrum, local kernel or honest-state hypotheses enter the theorem.
All physical reject projectors are constructed using the spectral theorem.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Core.OperatorTheory.ManyBody.Detectability.Internal.WindowKernels

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Projector onto the row space of C, equivalently the range of CᴴC. -/
def rowProjector (C : Op α) : Op α :=
  1 - kernelProjector (Matrix.isHermitian_conjTranspose_mul_self C)

structure ChoiTest (α : Type) where
  o : ℕ
  h : ℕ
  i : ℕ
  t : ℕ
  s : ℕ
  loc : α ≃ (Fin h × Fin t) × (Fin o × Fin i)
  gate : Matrix (Fin o) (Fin h × Fin i) ℂ
  rest : Op (Fin t)
  inverse : Op (Fin h × Fin t)
  label : Fin o → Fin s
  pass : Finset (Fin s)
  tilt : Fin s → ℂ

def ChoiTest.word (D : ChoiTest α) (p : α) : Fin D.s :=
  D.label (D.loc p).2.1

/-- The J columns are the gate Choi vector tensored with a spectator basis.
The normalization 1/(hi) enters the raw acceptance projector below. -/
def ChoiTest.J (D : ChoiTest α) : Matrix α (Fin D.t) ℂ :=
  Matrix.of fun p z => if (D.loc p).1.2 = z then
    D.gate (D.loc p).2.1 ((D.loc p).1.1,(D.loc p).2.2) else 0

def ChoiTest.raw (D : ChoiTest α) : Op α :=
  ((D.h * D.i : ℂ)⁻¹) • (D.J * D.rest * D.Jᴴ)

def ChoiTest.pre (D : ChoiTest α) : Op α :=
  (1 - D.raw) * inflate D.loc D.inverse

def ChoiTest.removeTilt (D : ChoiTest α) : Op α :=
  Matrix.diagonal fun p => (D.tilt (D.word p))⁻¹

/-- The support of the sandwiched raw rejection projector. -/
def ChoiTest.parent (D : ChoiTest α) : Op α :=
  rowProjector (D.pre * D.removeTilt)

def ChoiTest.output (D : ChoiTest α) : Op α :=
  Matrix.diagonal fun p => if D.word p ∈ D.pass then 0 else 1

def ChoiTest.filtered (D : ChoiTest α) : Op α :=
  inflate D.loc D.inverse * D.removeTilt

/-- A unitary on open inputs implements a public word exchange, possibly
with phases depending on the syndrome. Checked directly on the gate rows. -/
def ChoiTest.flips (D : ChoiTest α) : Prop :=
  ∀ a b : Fin D.s, a ≠ b →
    ∃ (π : Equiv.Perm (Fin D.o)) (ω : Fin D.o → ℂ) (A : Op (Fin D.i)),
      Aᴴ * A = 1 ∧ (∀ y, ‖ω y‖ = 1) ∧
      (∀ y, D.label (π y) = a ↔ D.label y = b) ∧
      (∀ y, D.label (π y) = b ↔ D.label y = a) ∧
      ∀ y h x, D.gate (π y) (h,x) = ω y * ∑ z, A x z * D.gate y (h,z)

def ChoiTest.form (D : ChoiTest α) : Prop :=
  0 < D.h ∧ 0 < D.i ∧ D.gateᴴ * D.gate = 1 ∧ D.gate * D.gateᴴ = 1 ∧
  D.rest.IsHermitian ∧ D.rest * D.rest = D.rest ∧
  (∃ F, F * D.inverse = 1) ∧ (∀ y, D.tilt y ≠ 0)

/-- Inverse decoding on a public symbol and fixed residual output index. -/
def ChoiTest.reverse (D : ChoiTest α) (y : Fin D.o) : Fin D.h × Fin D.i → ℂ :=
  fun p => star (D.gate y p)

/-- Each fixed syndrome and work string gives a code correcting erasure of
the protected h register. No Pauli normal form is required. -/
def ChoiTest.erases (D : ChoiTest α) : Prop :=
  ∃ (q : ℕ) (out : Fin D.s × Fin q ≃ Fin D.o),
    (∀ a z, D.label (out (a,z)) = a) ∧
    ∀ (z : Fin q) (P : Op (Fin D.h)), ∃ c : ℂ, ∀ a b : Fin D.s,
      overlap (D.reverse (out (a,z)))
        (inflate (Equiv.refl (Fin D.h × Fin D.i)) P *ᵥ D.reverse (out (b,z))) =
        if a = b then c else 0

def ChoiTest.valid (D : ChoiTest α) : Prop :=
  D.form ∧ (D.flips ∨ D.erases)

def ChoiTest.light (D : ChoiTest α) (ε : ℝ) : Prop :=
  (∑ j ∈ D.pass, ‖D.tilt j‖^2) ≤ ε^2 * ∑ j, ‖D.tilt j‖^2

def choiHamiltonian {m : ℕ} (D : Fin m → ChoiTest α) (p : Fin m → ℝ) : Op α :=
  ∑ i, ((p i / 2 : ℝ) : ℂ) • ((D i).parent + (D i).output)

/-- Exact inverse sandwich, spectral support and physical energy bound.
The final average is the half-and-half propagation and readout average. -/
def Claim.choi_barrier : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (m : ℕ) (D : Fin m → ChoiTest α)
    (p : Fin m → ℝ) (ε : ℝ), 0 < ε →
    (∀ i, (D i).valid ∧ (D i).light ε) →
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∃ x, ∀ i, (D i).word x ∈ (D i).pass) →
    (∀ i, (D i).raw.IsHermitian ∧ (D i).raw * (D i).raw = (D i).raw ∧
      ((D i).pre * (D i).removeTilt)ᴴ * ((D i).pre * (D i).removeTilt) =
        (D i).filteredᴴ * (1 - (D i).raw) * (D i).filtered ∧
      (D i).parent.IsHermitian ∧ (D i).parent * (D i).parent = (D i).parent) ∧
    (∀ v, (1-ε)/2 * vectorNormSq v ≤ energy (choiHamiltonian D p) v) ∧
    ∃ u, vectorNormSq u = 1 ∧ energy (choiHamiltonian D p) u ≤ 1/2

end
end TruthMines.Results.DistributedReadoutBarrier
