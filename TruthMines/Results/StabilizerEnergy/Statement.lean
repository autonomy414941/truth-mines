module

public import TruthMines.Core.InformationTheory.FiniteEntropy
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Stabilizer energy rounding and low-energy spectral weight

Work in one fixed stabilizer basis, identified with the computational basis.
A Pauli label has shift and phase coordinates. Blocks need only commute across
non-neighbors. They need not be tensor factors in the chosen basis.
-/

@[expose] public section

set_option autoImplicit false

open Finset TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace TruthMines.Results.StabilizerEnergy
noncomputable section

abbrev Bits (n : ℕ) := Fin n → ZMod 2
abbrev Word (n : ℕ) := Bits n × Bits n
abbrev Block (n : ℕ) := AddSubgroup (Word n)
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Bits n)
abbrev Op (n : ℕ) := Module.End ℂ (Vec n)

variable {n m : ℕ}

def pairing (a b : Bits n) : ZMod 2 := ∑ j, a j * b j

/-- Symplectic orthogonality. -/
def Compatible (p q : Word n) : Prop := pairing p.2 q.1 = pairing q.2 p.1

/-- The real representative Z^b X^a. The phase of the representative
does not affect its eigenspaces. -/
def pauli (p : Word n) : Op n where
  toFun v := WithLp.toLp 2 fun x =>
    (if pairing p.2 x = 0 then (1 : ℂ) else -1) * v (x + p.1)
  map_add' v w := by
    apply PiLp.ext
    intro x
    exact mul_add _ _ _
  map_smul' c v := by
    apply PiLp.ext
    intro x
    exact mul_left_comm _ c _

/-- Joint unit eigenvector of a maximal commuting Pauli system. -/
def Stabilizer (v : Vec n) : Prop :=
  ‖v‖ = 1 ∧ ∃ T : Finset (Word n),
    (∀ p, p ∈ T ↔ ∀ q ∈ T, Compatible p q) ∧
    ∀ p ∈ T, ∃ c : ℂ, pauli p v = c • v

def energy (H : Op n) (v : Vec n) : ℝ := (⟪v, H v⟫_ℂ).re

/-- The law of the computational basis measurement. -/
def born (v : Vec n) (hv : ‖v‖ = 1) : Law (Bits n) where
  w x := ‖v x‖ ^ 2
  nonneg _ := sq_nonneg _
  total := by rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]

def labels (v : Vec n) : Finset (Bits n) := univ.filter fun x => v x ≠ 0

def shifts (A : Block n) : AddSubgroup (Bits n) :=
  A.map (AddMonoidHom.fst _ _)

def elements {α : Type} [AddGroup α] [Fintype α] (A : AddSubgroup α) : Finset α :=
  univ.filter fun x => x ∈ A

def Across (A B : Block n) : Prop := ∀ p ∈ A, ∀ q ∈ B, Compatible p q

/-- A Pauli expansion using any containing additive block per term.
The coefficients can be complex, including the phases of Y factors. -/
structure Model (n m : ℕ) where
  block : Fin m → Block n
  coeff : Fin m → Word n → ℂ

namespace Model

variable (S : Model n m)

def term (i : Fin m) : Op n := ∑ p ∈ elements (S.block i), S.coeff i p • pauli p

def hamiltonian : Op n := ∑ i, S.term i

/-- Count a term itself and all blocks failing to commute with its block. -/
def neighbors (i : Fin m) : Finset (Fin m) :=
  univ.filter fun j => i = j ∨ ¬ Across (S.block i) (S.block j)

def Degree (g : ℕ) : Prop := ∀ i, (S.neighbors i).card ≤ g

/-- Pointwise hypotheses on actual operators. -/
structure Effects : Prop where
  symmetric : ∀ i, (S.term i).IsSymmetric
  nonneg : ∀ i v, 0 ≤ energy (S.term i) v
  contract : ∀ i v, ‖S.term i v‖ ≤ ‖v‖

theorem Effects.total {S : Model n m} (h : S.Effects) : S.hamiltonian.IsSymmetric := by
  intro v w
  simp only [hamiltonian, LinearMap.sum_apply, sum_inner, inner_sum]
  exact sum_congr rfl fun i _ => h.symmetric i v w

/-- Probability of energy at most b, summed over the entire low eigenspace.
Use the spectral theorem for the given Hamiltonian. -/
def low (h : S.Effects) (b : ℝ) (v : Vec n) : ℝ :=
  ∑ i with h.total.eigenvalues rfl i ≤ b, ‖⟪h.total.eigenvectorBasis rfl i, v⟫_ℂ‖ ^ 2

end Model

/-- Counts containing shift sets for all words of length at most t.
Repeating an index costs no further shifts. -/
def growth (m r t : ℕ) : ℕ := r ^ t * ∑ j ∈ range (t + 1), Nat.choose m j

/-- Dimension-free transfer from Shannon entropy to the mean, and from
coherent support size to an exponentially small spectral probability.
Energies are extensive. Entropies use natural logarithms. -/
def Claim.transfer : Prop :=
  ∀ (n m g : ℕ) (S : Model n m) (h : S.Effects), S.Degree g →
  ∀ (v : Vec n) (hv : ‖v‖ = 1) (s : ℝ), 0 < s →
    (∃ u : Vec n, Stabilizer u ∧ energy S.hamiltonian u ≤
        energy S.hamiltonian v + 4 * m * s + 4 * g * (born v hv).entropy / s ^ 2) ∧
    (∀ (a : ℝ) (r t : ℕ), 0 < m → 0 ≤ a → a + 16 * s ≤ 1 → 0 < r →
      (∀ i, (elements (shifts (S.block i))).card ≤ r) →
      (∀ u, Stabilizer u → (a + 16 * s) * m ≤ energy S.hamiltonian u) →
      (g : ℝ) * Real.log ((labels v).card * growth m r t : ℕ) ≤ s ^ 3 * m →
      4 * s * S.low h (a * m) v ≤ (1 - 4 * s) ^ (2 * t))

/-- A quantum state, including singular densities. -/
structure Density (n : ℕ) where
  op : Op n
  symm : op.IsSymmetric
  nonneg : ∀ u, 0 ≤ energy op u
  mass : (LinearMap.trace ℂ (Vec n) op).re = 1

namespace Density

variable (ρ : Density n)

/-- Expectation of an observable on the given state. -/
def avg (A : Op n) : ℝ := (LinearMap.trace ℂ (Vec n) (A * ρ.op)).re

/-- Von Neumann entropy with the usual zero convention. -/
def entropy : ℝ :=
  ∑ i, -(ρ.symm.eigenvalues rfl i * Real.log (ρ.symm.eigenvalues rfl i))

def standard (x : Bits n) : Vec n := EuclideanSpace.basisFun (Bits n) ℂ x

/-- Entropy increase on forgetting all off-diagonal entries. -/
def coherence : ℝ :=
  (∑ x, -(energy ρ.op (standard x) * Real.log (energy ρ.op (standard x)))) - ρ.entropy

def diagonal : Prop :=
  ∀ x, ρ.op (standard x) = (energy ρ.op (standard x) : ℂ) • standard x

/-- One-sided operator domination. -/
def below (ω : Density n) (R : ℝ) : Prop :=
  ∀ u, energy ρ.op u ≤ R * energy ω.op u

def band {S : Model n m} (h : S.Effects) (b : ℝ) : ℝ :=
  ∑ i with h.total.eigenvalues rfl i ≤ b, energy ρ.op (h.total.eigenvectorBasis rfl i)

end Density

/-- Mixed-state stabilizer rounding and dimension-independent lower tails.
The exponential rate and the allowed log domination both have scale m/g.
The bound is independent of the shift counts even for noncommuting terms. -/
def Claim.concentration : Prop :=
  ∀ (n m g : ℕ) (S : Model n m) (h : S.Effects), S.Degree g →
  ∀ (ρ : Density n) (s : ℝ), 0 < s →
    (∃ u : Vec n, Stabilizer u ∧ energy S.hamiltonian u ≤
        ρ.avg S.hamiltonian + 4 * m * s + 2 * g * ρ.coherence / s ^ 2) ∧
    (∀ (a R : ℝ) (ω : Density n) (t : ℕ), 0 < m → 0 ≤ a → a + 16 * s ≤ 1 →
      1 ≤ R → ω.diagonal → ρ.below ω R →
      (∀ u, Stabilizer u → (a + 16 * s) * m ≤ energy S.hamiltonian u) →
      g * Real.log R ≤ s ^ 3 * m → 4 * (g : ℝ) * t ≤ s ^ 2 * m →
      ρ.band h (a * m) ≤ (1 - 4 * s ^ 2) ^ t)

end
end TruthMines.Results.StabilizerEnergy
