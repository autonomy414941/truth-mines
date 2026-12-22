/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.UnaryClock

/-!
# The standard five-local history Hamiltonian at its initialized endpoint

The propagation term is half the Gram matrix of a guarded difference: on a
lower clock word, subtract the upper word after applying the inverse gate.
The exact matrix acts on every clock word, not just those encoding a time.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {T n : ℕ}

/-- The computational basis of the data qubits. -/
abbrev Data (n : ℕ) := Qubits (Fin n)

/-- The joint clock-and-data computational basis. -/
abbrev Basis (T n : ℕ) := Clock T × Data n

/-- A finite circuit of gates, each acting on at most two data qubits. -/
abbrev Circuit (T n : ℕ) := Fin T → Gate n

/-- Projection onto clock words which violate the indicated adjacent pair. -/
def clockPenalty (n : ℕ) (j : Fin (T - 1)) : Op (Basis T n) := by
  classical
  exact Matrix.diagonal fun x => if Violation j x.1 then 1 else 0

/-- Penalize the specified values of one physical clock and one data qubit. -/
def endpointBitPenalty (i : Fin T) (j : Fin n) (a b : Fin 2) : Op (Basis T n) :=
  Matrix.diagonal fun x => if x.1 i = a ∧ x.2 j = b then 1 else 0

theorem endpointBitPenalty_posSemidef (i : Fin T) (j : Fin n) (a b : Fin 2) :
    (endpointBitPenalty i j a b).PosSemidef := by
  unfold endpointBitPenalty
  apply Matrix.PosSemidef.diagonal
  intro x
  by_cases h : x.1 i = a ∧ x.2 j = b <;> simp [h]

/-- Penalize data bit j equal to one when the first unary clock bit is zero. -/
def inputPenalty (hT : 0 < T) (j : Fin n) : Op (Basis T n) :=
  endpointBitPenalty ⟨0, hT⟩ j 0 1

/-- Keep only the lower clock patterns of a guarded transition. -/
def lowerProjector (k : Fin T) : Op (Clock T) := by
  classical
  exact Matrix.diagonal fun x => if LowerGuard k x then 1 else 0

/-- Pull an upper clock amplitude back to the matching lower word. -/
def pullTransition (k : Fin T) : Op (Clock T) := by
  classical
  exact Matrix.of fun x y => if LowerGuard k x ∧ y = raise k x then 1 else 0

/-- The guarded amplitude difference; the inverse gate acts on the pulled-back
upper row. Its squared norm has one contribution per lower word. -/
def propagationDifference (G : Circuit T n) (k : Fin T) : Op (Basis T n) :=
  lowerProjector k ⊗ₖ (1 : Op (Data n)) - pullTransition k ⊗ₖ (G k).onRegisterᴴ

/-- One positive propagation term with the usual one-half normalization. -/
def propagationTerm (G : Circuit T n) (k : Fin T) : Op (Basis T n) :=
  (1 / 2 : ℂ) • ((propagationDifference G k)ᴴ * propagationDifference G k)

/-- The three families of terms in the initialized endpoint. -/
abbrev TermIndex (T n : ℕ) := Fin (T - 1) ⊕ (Fin n ⊕ Fin T)

/-- The clock, input and propagation terms, indexed separately. -/
def endpointTerm (hT : 0 < T) (G : Circuit T n) : TermIndex T n → Op (Basis T n)
  | .inl j => clockPenalty n j
  | .inr (.inl j) => inputPenalty hT j
  | .inr (.inr k) => propagationTerm G k

/-- The physical initialized endpoint Hamiltonian on T + n qubits. -/
def endpointHamiltonian (hT : 0 < T) (G : Circuit T n) : Op (Basis T n) :=
  ∑ q : TermIndex T n, endpointTerm hT G q

theorem endpointTerm_posSemidef (hT : 0 < T) (G : Circuit T n)
    (q : TermIndex T n) : (endpointTerm hT G q).PosSemidef := by
  classical
  rcases q with j | j | k
  · apply Matrix.PosSemidef.diagonal
    intro x
    by_cases h : Violation j x.1 <;> simp [h]
  · exact endpointBitPenalty_posSemidef ⟨0, hT⟩ j 0 1
  · apply (Matrix.posSemidef_conjTranspose_mul_self (propagationDifference G k)).smul
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem endpointHamiltonian_posSemidef (hT : 0 < T) (G : Circuit T n) :
    (endpointHamiltonian hT G).PosSemidef :=
  Matrix.posSemidef_sum _ fun q _ => endpointTerm_posSemidef hT G q

/-- The ordered gate product, kept constant after the circuit ends. -/
def prefixNat (G : Circuit T n) : ℕ → Op (Data n)
  | 0 => 1
  | j + 1 => if hj : j < T then (G ⟨j, hj⟩).onRegister * prefixNat G j
    else prefixNat G j

/-- The ordered product of gates strictly before time t. -/
def circuitPrefix (G : Circuit T n) (t : Fin (T + 1)) : Op (Data n) :=
  prefixNat G t.val

@[simp] theorem prefix_zero (G : Circuit T n) : circuitPrefix G 0 = 1 := rfl

theorem prefix_succ (G : Circuit T n) (k : Fin T) :
    circuitPrefix G k.succ = (G k).onRegister * circuitPrefix G k.castSucc := by
  change prefixNat G (k.val + 1) = _ * prefixNat G k.val
  simp [prefixNat, k.isLt]

theorem prefix_unitary (G : Circuit T n) (t : Fin (T + 1)) :
    circuitPrefix G t ∈ Matrix.unitaryGroup (Data n) ℂ := by
  have h : ∀ j, prefixNat G j ∈ Matrix.unitaryGroup (Data n) ℂ := by
    intro j
    induction j with
    | zero => exact one_mem _
    | succ j ih =>
      simp only [prefixNat]
      split
      · exact mul_mem (Gate.onRegister_unitary _) ih
      · exact ih
  exact h t.val

/-- The initial computational basis vector with all data bits zero. -/
def inputZero (n : ℕ) : Data n → ℂ :=
  fun x => if x = (fun _ => 0) then 1 else 0

/-- The standard history amplitude starting from an arbitrary data state.
This extends by zero to the illegal physical clock words. -/
def historyOf (G : Circuit T n) (w : Data n → ℂ) (p : Basis T n) : ℂ :=
  ((√((T : ℝ) + 1))⁻¹ : ℝ) •
    ∑ t : Fin (T + 1), if p.1 = unary t then (circuitPrefix G t *ᵥ w) p.2 else 0

/-- The standard initialized history from the all-zero data state. -/
def history (G : Circuit T n) : Basis T n → ℂ :=
  historyOf G (inputZero n)

/-- Coordinate squared norm in the orthonormal computational basis. -/
def vectorNormSq {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : ℝ :=
  ∑ p, ‖ψ p‖ ^ 2

/-- The usual complex inner product, conjugate-linear in the first argument. -/
def overlap {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ) : ℂ :=
  star ψ ⬝ᵥ φ

/-- The real Rayleigh expectation of a system matrix in a coordinate vector. -/
def energy {ι : Type*} [Fintype ι] (H : Op ι) (ψ : ι → ℂ) : ℝ :=
  (overlap ψ (H *ᵥ ψ)).re

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
