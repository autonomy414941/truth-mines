/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.Interpolation
public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.InterpolationVariational

/-!
# Initial diagonal gap and the trial history energy

The diagonal initial Hamiltonian counts actual local defects. Outside the
all-zero word there is at least one defect. The final history, used as a trial
state at intermediate parameters, pays only for the first clock qubit.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {T n : ℕ}

private theorem word_has_one {q : Data n} (h : q ≠ zeroWord n) : ∃ j : Fin n, q j = 1 := by
  classical
  by_contra hv
  apply h
  funext j
  have hj : q j ≠ 1 := fun hj => hv ⟨j, hj⟩
  have hval : (q j).val ≠ 1 := fun hv => hj (Fin.ext hv)
  have hlt := (q j).isLt
  exact Fin.ext (by change (q j).val = 0; omega)

theorem initialWeight_ge_one (hT : 0 < T) (p : Basis T n) (hp : p ≠ initialWord T n) :
    1 ≤ initialWeight hT p := by
  classical
  rcases p with ⟨x, y⟩
  let C : ℝ := ∑ j : Fin (T - 1), if Violation j x then 1 else 0
  let D : ℝ := ∑ j : Fin n, if x ⟨0, hT⟩ = 0 ∧ y j = 1 then 1 else 0
  let B : ℝ := if x ⟨0, hT⟩ = 1 then 1 else 0
  have hC (j : Fin (T - 1)) : 0 ≤ (if Violation j x then 1 else 0 : ℝ) := by
    split <;> norm_num
  have hD (j : Fin n) : 0 ≤ (if x ⟨0, hT⟩ = 0 ∧ y j = 1 then 1 else 0 : ℝ) := by
    split <;> norm_num
  have hC0 : 0 ≤ C := sum_nonneg fun j _ => hC j
  have hD0 : 0 ≤ D := sum_nonneg fun j _ => hD j
  have hB0 : 0 ≤ B := by unfold B; split <;> norm_num
  change 1 ≤ C + D + B
  rcases unary_or_violation x with ⟨t, ht⟩ | ⟨j, hj⟩
  · by_cases hz : t = 0
    · subst t
      have hy : y ≠ zeroWord n := by
        intro hy
        apply hp
        exact Prod.ext ht hy
      obtain ⟨j, hj⟩ := word_has_one hy
      have hx : x ⟨0, hT⟩ = 0 := by simp [ht, unary]
      have h : 1 ≤ D := by
        simpa only [ite_eq_left (And.intro hx hj)] using
          single_le_sum (fun i _ => hD i) (mem_univ j)
      linarith
    · have ht0 : 0 < t.val := Nat.pos_of_ne_zero fun h => hz (Fin.ext h)
      have h : B = 1 := by simp [B, ht, unary, ht0]
      linarith
  · have h : 1 ≤ C := by
      simpa only [ite_eq_left hj] using single_le_sum (fun i _ => hC i) (mem_univ j)
    linarith

/-- The initial Hamiltonian has a Rayleigh gap of one away from the all-zero word. -/
theorem initial_energy_gap (hT : 0 < T) (ψ : Basis T n → ℂ)
    (hψ : ψ (initialWord T n) = 0) :
    vectorNormSq ψ ≤ energy (initialHamiltonian hT n) ψ := by
  classical
  unfold initialHamiltonian vectorNormSq
  rw [energy_real_diagonal]
  refine sum_le_sum fun p _ => ?_
  by_cases h : p = initialWord T n
  · simp [h, hψ]
  · simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (initialWeight_ge_one hT p h) (sq_nonneg ‖ψ p‖)

theorem energy_add {ι : Type*} [Fintype ι] (A B : Op ι) (ψ : ι → ℂ) :
    energy (A + B) ψ = energy A ψ + energy B ψ := by
  simp [energy, overlap, Matrix.add_mulVec, dotProduct_add]

theorem energy_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {A : Op ι}
    (hA : A.PosSemidef) (ψ : ι → ℂ) : 0 ≤ energy A ψ :=
  (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg ψ)).1

private theorem clockInitialization_history (hT : 0 < T) (G : Circuit T n) :
    energy (clockInitialization hT n) (history G) = 1 - ((T : ℝ) + 1)⁻¹ := by
  classical
  let p₀ : Fin T := ⟨0, hT⟩
  let d (p : Basis T n) : ℝ := if p.1 p₀ = 1 then 1 else 0
  have hD : clockInitialization hT n = Matrix.diagonal (fun p => (d p : ℂ)) := by
    unfold clockInitialization
    congr 1
    funext p
    by_cases h : p.1 p₀ = 1 <;> simp [d, p₀, h]
  let f (x : Clock T) : ℝ :=
    if x p₀ = 1 then vectorNormSq (dataSlice (history G) x) else 0
  rw [hD, energy_real_diagonal, Fintype.sum_prod_type]
  have hs : (∑ x : Clock T, ∑ y : Data n, d (x, y) * ‖history G (x, y)‖ ^ 2) =
      ∑ x, f x := by
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x p₀ = 1 <;> simp [d, f, h, vectorNormSq, dataSlice]
  have hfilter : (∑ x, f x) = ∑ x, if IsLegal x then f x else 0 := by
    refine sum_congr rfl fun x _ => ?_
    by_cases h : IsLegal x <;> simp [f, h, history_slice_mass]
  rw [hs, hfilter, sum_legal]
  have htime (t : Fin (T + 1)) :
      f (unary t) = if t = 0 then 0 else ((T : ℝ) + 1)⁻¹ := by
    by_cases hz : t = 0
    · simp [f, hz, unary, p₀]
    · have hpos : 0 < t.val := Nat.pos_of_ne_zero fun h => hz (Fin.ext h)
      have hlegal : IsLegal (unary t) := ⟨t, rfl⟩
      simp [f, unary, p₀, hz, hpos, history_slice_mass, hlegal]
  simp_rw [htime]
  rw [Fin.sum_univ_succ]
  simp only [ite_true, Fin.succ_ne_zero, ite_false, zero_add, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn : ((T : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- The final history pays only the initial clock penalty at the starting
endpoint. Each of its T + 1 legal clock slices has the same squared norm. -/
theorem initial_energy_history (hT : 0 < T) (G : Circuit T n) :
    energy (initialHamiltonian hT n) (history G) = 1 - ((T : ℝ) + 1)⁻¹ := by
  classical
  let C := ∑ j : Fin (T - 1), energy (clockPenalty n j) (history G)
  let I := ∑ j : Fin n, energy (inputPenalty hT j) (history G)
  let P := ∑ k : Fin T, energy (propagationTerm G k) (history G)
  have hC : 0 ≤ C := sum_nonneg fun j _ =>
    energy_nonneg_of_posSemidef (endpointTerm_posSemidef hT G (.inl j)) _
  have hI : 0 ≤ I := sum_nonneg fun j _ =>
    energy_nonneg_of_posSemidef (endpointTerm_posSemidef hT G (.inr (.inl j))) _
  have hP : 0 ≤ P := sum_nonneg fun k _ =>
    energy_nonneg_of_posSemidef (endpointTerm_posSemidef hT G (.inr (.inr k))) _
  have hE : energy (endpointHamiltonian hT G) (history G) = 0 := by
    simp [energy, overlap, endpoint_annihilates_history]
  rw [endpointHamiltonian, energy_sum, Fintype.sum_sum_type, Fintype.sum_sum_type] at hE
  change C + (I + P) = 0 at hE
  have hzero : C + I = 0 := le_antisymm (by linarith) (add_nonneg hC hI)
  rw [initialHamiltonian_eq_sum, energy_add, energy_add, energy_sum, energy_sum]
  change C + I + energy (clockInitialization hT n) (history G) = _
  rw [hzero, zero_add, clockInitialization_history]

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
