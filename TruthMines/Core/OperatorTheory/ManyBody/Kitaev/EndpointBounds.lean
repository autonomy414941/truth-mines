/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.EndpointEnergy

/-!
# Controlling the legal and illegal clock mass

The diagonal penalties control the illegal-clock mass and the initial data
amplitude. The legal contribution of each propagation term controls one squared
increment of the gauge-transformed path.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {T n : ℕ}

/-- A legal clock word is the unary encoding of some time. -/
def IsLegal (x : Clock T) : Prop := ∃ t : Fin (T + 1), x = unary t

theorem sum_legal {R : Type*} [AddCommMonoid R] (f : Clock T → R) :
    (∑ x : Clock T, (by classical exact if IsLegal x then f x else 0)) =
      ∑ t : Fin (T + 1), f (unary t) := by
  classical
  rw [← sum_filter]
  have he : univ.filter IsLegal = (univ : Finset (Fin (T + 1))).image unary := by
    ext x
    simp [IsLegal, eq_comm]
  rw [he, sum_image (fun _ _ _ _ h => unary_injective _ h)]

/-- The squared mass of all physical clock words that do not encode a time. -/
def illegalMass (ψ : Basis T n → ℂ) : ℝ := by
  classical
  exact ∑ x : Clock T, if IsLegal x then 0 else vectorNormSq (dataSlice ψ x)

theorem illegalMass_nonneg (ψ : Basis T n → ℂ) : 0 ≤ illegalMass ψ := by
  classical
  apply sum_nonneg
  intro x _
  split
  · exact le_rfl
  · exact vectorNormSq_nonneg _

theorem mass_decomposition (G : Circuit T n) (ψ : Basis T n → ℂ) :
    vectorNormSq ψ = illegalMass ψ + ∑ t, vectorNormSq (gauge G ψ t) := by
  classical
  simp only [gauge_norm]
  let f (x : Clock T) := vectorNormSq (dataSlice ψ x)
  change _ = illegalMass ψ + ∑ t : Fin (T + 1), f (unary t)
  rw [← sum_legal f, illegalMass, ← sum_add_distrib, vectorNormSq, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  change f x = (if IsLegal x then 0 else f x) + (if IsLegal x then f x else 0)
  by_cases h : IsLegal x <;> simp [h]

theorem clock_controls_illegal (ψ : Basis T n → ℂ) :
    illegalMass ψ ≤ ∑ j : Fin (T - 1), energy (clockPenalty n j) ψ := by
  classical
  simp_rw [clockPenalty_cost]
  rw [sum_comm, illegalMass]
  refine sum_le_sum fun x _ => ?_
  have hnonneg (j : Fin (T - 1)) :
      0 ≤ if Violation j x then vectorNormSq (dataSlice ψ x) else 0 := by
    by_cases h : Violation j x <;> simp [h, vectorNormSq_nonneg]
  by_cases h : IsLegal x
  · rw [ite_eq_left h]
    exact sum_nonneg fun j _ => hnonneg j
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := (unary_or_violation x).resolve_left h
    have hb := single_le_sum (fun i _ => hnonneg i) (mem_univ j)
    simpa only [ite_eq_left hj] using hb

/-- The all-zero computational word of the data register. -/
abbrev zeroWord (n : ℕ) : Data n := fun _ => 0

/-- The data word has zeros on the selected initialized sites. -/
def initializedOn (ancilla : Finset (Fin n)) (x : Data n) : Prop :=
  ∀ j ∈ ancilla, x j = 0

/-- Squared gauge-frame mass lying outside the selected input condition. -/
def selectedInputError (G : Circuit T n) (ψ : Basis T n → ℂ)
    (ancilla : Finset (Fin n)) : ℝ := by
  classical
  exact ∑ y : Data n, if initializedOn ancilla y then 0 else ‖gauge G ψ 0 y‖ ^ 2

/-- The gauge-frame amplitude rejected by the initialized data condition. -/
def inputError (G : Circuit T n) (ψ : Basis T n → ℂ) : ℝ :=
  ∑ y : Data n, if y = zeroWord n then 0 else ‖gauge G ψ 0 y‖ ^ 2

/-- The sum of the squared increments of the legal slices in the moving frame. -/
def stepError (G : Circuit T n) (ψ : Basis T n → ℂ) : ℝ :=
  ∑ k : Fin T, vectorNormSq (gauge G ψ k.succ - gauge G ψ k.castSucc)

theorem inputError_nonneg (G : Circuit T n) (ψ : Basis T n → ℂ) :
    0 ≤ inputError G ψ := by
  refine sum_nonneg fun _ _ => ?_
  split
  · exact le_rfl
  · exact sq_nonneg _

theorem stepError_nonneg (G : Circuit T n) (ψ : Basis T n → ℂ) :
    0 ≤ stepError G ψ :=
  sum_nonneg fun _ _ => vectorNormSq_nonneg _

/-- At time zero, every word rejected by the input condition is charged
at least once by the selected physical input tests. -/
theorem selected_input_controls_anchor (hT : 0 < T) (G : Circuit T n) (ψ : Basis T n → ℂ)
    (ancilla : Finset (Fin n)) : selectedInputError G ψ ancilla ≤
      ∑ j ∈ ancilla, energy (inputPenalty hT j) ψ := by
  classical
  let x : Clock T := unary (0 : Fin (T + 1))
  have hx : x ⟨0, hT⟩ = 0 := by simp [x, unary]
  have hnode (j : Fin n) :
      (∑ y : Data n, if y j = 1 then ‖ψ (x, y)‖ ^ 2 else 0) ≤
        energy (inputPenalty hT j) ψ := by
    rw [inputPenalty_cost]
    have h := single_le_sum (f := fun c : Clock T =>
        ∑ y : Data n, if c ⟨0, hT⟩ = 0 ∧ y j = 1 then ‖ψ (c, y)‖ ^ 2 else 0)
      (fun c _ => sum_nonneg fun y _ => (by split <;> positivity :
        0 ≤ if c ⟨0, hT⟩ = 0 ∧ y j = 1 then ‖ψ (c, y)‖ ^ 2 else 0)) (mem_univ x)
    simpa [hx] using h
  calc
    selectedInputError G ψ ancilla ≤ ∑ y : Data n, ∑ j ∈ ancilla, if y j = 1 then ‖ψ (x, y)‖ ^ 2 else 0 := by
      unfold selectedInputError
      simp only [gauge_zero]
      refine sum_le_sum fun y _ => ?_
      have hn (j : Fin n) : 0 ≤ if y j = 1 then ‖ψ (x, y)‖ ^ 2 else 0 := by
        split <;> positivity
      by_cases hy : initializedOn ancilla y
      · rw [ite_eq_left hy]
        exact sum_nonneg fun j _ => hn j
      · obtain ⟨j, hjmem, hj⟩ : ∃ j ∈ ancilla, y j ≠ 0 := by
          by_contra hnone
          apply hy
          intro j hj
          by_contra h
          exact hnone ⟨j, hj, h⟩
        have hj1 : y j = 1 := by
          have h₀ : (y j).val ≠ 0 := fun e => hj (Fin.ext e)
          have h₂ := (y j).isLt
          exact Fin.ext (by change (y j).val = 1; omega)
        have h := single_le_sum (fun j _ => hn j) hjmem
        simpa [hy, hj1, dataSlice, x] using h
    _ = ∑ j ∈ ancilla, ∑ y : Data n, if y j = 1 then ‖ψ (x, y)‖ ^ 2 else 0 := sum_comm
    _ ≤ _ := sum_le_sum fun j _ => hnode j

theorem input_controls_anchor (hT : 0 < T) (G : Circuit T n) (ψ : Basis T n → ℂ) :
    inputError G ψ ≤ ∑ j : Fin n, energy (inputPenalty hT j) ψ := by
  classical
  have h (y : Data n) : initializedOn univ y ↔ y = zeroWord n := by
    simp only [initializedOn, mem_univ, true_implies, funext_iff]
  simpa only [selectedInputError, h, inputError] using
    selected_input_controls_anchor hT G ψ univ

/-- The guarded propagation cost contains the actual legal gauge increment. -/
private theorem step_norm_eq (G : Circuit T n) (ψ : Basis T n → ℂ) (k : Fin T) :
    vectorNormSq (gauge G ψ k.succ - gauge G ψ k.castSucc) =
      vectorNormSq (dataSlice (propagationDifference G k *ᵥ ψ) (unary k.castSucc)) := by
  classical
  have h := (lowerGuard_unary k k.castSucc).2 rfl
  rw [propagation_slice, ite_eq_left h, raise_unary]
  let d := dataSlice ψ (unary k.castSucc) -
    (G k).onRegisterᴴ *ᵥ dataSlice ψ (unary k.succ)
  change vectorNormSq (gauge G ψ k.succ - gauge G ψ k.castSucc) = vectorNormSq d
  have hg : gauge G ψ k.castSucc - gauge G ψ k.succ = (circuitPrefix G k.castSucc)ᴴ *ᵥ d := by
    simp only [gauge, d, prefix_succ, Matrix.conjTranspose_mul,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  calc
    vectorNormSq (gauge G ψ k.succ - gauge G ψ k.castSucc) =
        vectorNormSq (gauge G ψ k.castSucc - gauge G ψ k.succ) := by
      exact vectorNormSq_sub_rev _ _
    _ = vectorNormSq d := by
      rw [hg, vectorNormSq_unitary (unitary_adjoint (prefix_unitary G k.castSucc))]

/-- The half-weight physical propagation terms control all legal increments. -/
theorem propagation_controls_steps (G : Circuit T n) (ψ : Basis T n → ℂ) :
    (1 / 2) * stepError G ψ ≤ ∑ k : Fin T, energy (propagationTerm G k) ψ := by
  unfold stepError
  rw [mul_sum]
  refine sum_le_sum (fun k _ => ?_)
  rw [propagation_cost, step_norm_eq]
  exact mul_le_mul_of_nonneg_left (slice_norm_le _ _) (by norm_num)

theorem total_energy_bound (hT : 0 < T) (G : Circuit T n) (ψ : Basis T n → ℂ) :
    illegalMass ψ + inputError G ψ + (1 / 2) * stepError G ψ ≤
      energy (endpointHamiltonian hT G) ψ := by
  unfold endpointHamiltonian
  rw [energy_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [endpointTerm]
  rw [← add_assoc]
  exact add_le_add (add_le_add (clock_controls_illegal ψ) (input_controls_anchor hT G ψ))
    (propagation_controls_steps G ψ)

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
