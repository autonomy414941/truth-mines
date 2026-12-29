module

public import TruthMines.Results.StabilizerEnergy.TraceFunction
public import TruthMines.Results.StabilizerEnergy.HellingerScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A squared root-distance estimate for entropy increments
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

namespace Density

variable {n : ℕ}
variable (ρ σ : Density n)

def rootGap : ℝ :=
  ∑ i, ∑ j, (Real.sqrt (ρ.p i) - Real.sqrt (σ.p j))^2 * ‖⟪ρ.b i, σ.b j⟫_ℂ‖^2

theorem rootGap_nonneg : 0 ≤ ρ.rootGap σ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem row_weight (w : Eig n → ℝ) :
    (∑ i, ∑ j, w i * ‖⟪ρ.b i, σ.b j⟫_ℂ‖ ^ 2) = ∑ i, w i := by
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, basis_left, ρ.b.orthonormal.1, one_pow, mul_one]

theorem col_weight (w : Eig n → ℝ) :
    (∑ i, ∑ j, w j * ‖⟪ρ.b i, σ.b j⟫_ℂ‖ ^ 2) = ∑ j, w j := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, basis_right, σ.b.orthonormal.1, one_pow, mul_one]

variable {ρ σ}

theorem Agrees.root_le (h : ρ.Agrees σ) : ρ.rootGap σ ≤ σ.entropy - ρ.entropy := by
  have e := (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    weighted_sqrt (ρ.p_pos i) (σ.p_pos j) (sq_nonneg _) (h.zero_mass i j))
  simp only [sum_add_distrib, sum_sub_distrib] at e
  rw [row_weight ρ σ (fun i => ρ.p i * Real.log (ρ.p i)), h.weighted Real.log,
    row_weight ρ σ ρ.p, col_weight ρ σ σ.p, ρ.p_sum, σ.p_sum] at e
  change _ ≤ (∑ j, -(σ.p j * Real.log (σ.p j))) - ∑ i, -(ρ.p i * Real.log (ρ.p i))
  rw [sum_neg_distrib, sum_neg_distrib]
  exact e.trans_eq (by ring)

theorem Agrees.entropy_le (h : ρ.Agrees σ) : ρ.entropy ≤ σ.entropy :=
  sub_nonneg.mp ((ρ.rootGap_nonneg σ).trans h.root_le)

variable (ρ σ)

theorem field_sq {T : Op n} (hs : T.IsSymmetric) (hc : ∀ x, ‖T x‖ ≤ ‖x‖) :
    (∑ i, ∑ j, (ρ.p i + σ.p j) * ‖⟪σ.b j, T (ρ.b i)⟫_ℂ‖^2) ≤ 2 := by
  simp only [add_mul, sum_add_distrib]
  have l : (∑ i, ∑ j, ρ.p i * ‖⟪σ.b j, T (ρ.b i)⟫_ℂ‖^2) ≤ 1 := by
    rw [← ρ.p_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_sum, basis_right]
    exact mul_le_of_le_one_right (ρ.p_pos i)
      (by simpa [ρ.b.orthonormal.1 i] using pow_le_pow_left₀ (norm_nonneg _) (hc (ρ.b i)) 2)
  have r : (∑ i, ∑ j, σ.p j * ‖⟪σ.b j, T (ρ.b i)⟫_ℂ‖^2) ≤ 1 := by
    rw [sum_comm, ← σ.p_sum]
    apply sum_le_sum
    intro j _
    simp_rw [← hs (σ.b j)]
    rw [← mul_sum, basis_left]
    exact mul_le_of_le_one_right (σ.p_pos j)
      (by simpa [σ.b.orthonormal.1 j] using pow_le_pow_left₀ (norm_nonneg _) (hc (σ.b j)) 2)
  exact (add_le_add l r).trans_eq (by norm_num)

theorem change_sum {T : Op n} (s : ℝ) :
    s * (σ.avg T - ρ.avg T) =
      ∑ i, ∑ j, s * (σ.p j - ρ.p i) *
        (⟪ρ.b i, σ.b j⟫_ℂ * ⟪σ.b j, T (ρ.b i)⟫_ℂ).re := by
  simp only [mul_sub, sub_mul, sum_sub_distrib, mul_assoc s, ← mul_sum, avg_spec]
  congr 1
  · rw [sum_comm (f := fun i j => σ.p j *
      (⟪ρ.b i, σ.b j⟫_ℂ * ⟪σ.b j, T (ρ.b i)⟫_ℂ).re)]
    apply congrArg (s * ·)
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, ← Complex.re_sum]
    congr 2
    rw [energy]
    conv_lhs => rhs; rhs; rw [← ρ.b.sum_repr' (σ.b j)]
    simp only [map_sum, inner_sum, map_smul, inner_smul_right]
  · apply congrArg (s * ·)
    apply sum_congr rfl
    intro i _
    rw [← Complex.re_sum, σ.b.sum_inner_mul_inner, energy]

variable {ρ σ}
theorem Agrees.expectation (h : ρ.Agrees σ) {T : Op n}
    (hs : T.IsSymmetric) (hc : ∀ x, ‖T x‖ ≤ ‖x‖) {s : ℝ} (hp : 0 < s)
    (he : σ.entropy - ρ.entropy ≤ s^2) :
    σ.avg T ≤ ρ.avg T + 2*s := by
  have e := (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    scalar_jump (ρ.p_pos i) (σ.p_pos j) hp ⟪ρ.b i, σ.b j⟫_ℂ ⟪σ.b j, T (ρ.b i)⟫_ℂ)
  rw [← change_sum] at e
  simp only [sum_add_distrib, ← mul_sum] at e
  have hsq := mul_le_mul_of_nonneg_left (ρ.field_sq σ hs hc) (half_pos (sq_pos_of_pos hp)).le
  apply le_of_mul_le_mul_left _ hp
  have hl : ρ.rootGap σ ≤ s^2 := h.root_le.trans he
  unfold rootGap at hl
  linarith only [e, hsq, hl]

end Density

end TruthMines.Results.StabilizerEnergy
