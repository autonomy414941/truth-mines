module

public import TruthMines.Results.FlatMarginal.Averages
public import TruthMines.Results.FlatMarginal.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifting the ensemble moment bound coordinate by coordinate
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.FlatMarginal

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {I S J E R : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype E] [Fintype R]
variable {η c : ℝ}

variable {v : E → I → ℂ} {B : I → I → Op R}

def diagonal (B : I → I → Op R) : Op R := Finset.expect Finset.univ fun i => B i i

theorem meanOp_coord (P : E → Op R) (x : Vec R) (i : R) :
    Finset.expect Finset.univ P x i = Finset.expect Finset.univ fun a => P a x i := by
  rw [meanOp_apply, PiLp.smul_apply, vec_sum]
  rw [smul_eq_mul, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

theorem output_coord (B : I → I → Op R) (u : I → ℂ) (x : Vec R) (k : R) :
    output B u x k = eval u (fun i j => B i j x k) := by
  simp only [output, LinearMap.sum_apply, vec_sum, LinearMap.smul_apply, PiLp.smul_apply,
    smul_eq_mul, eval]

theorem Ensemble.first (hv : Ensemble v η) (B : I → I → Op R) :
    Finset.expect Finset.univ (fun a => output B (v a)) = diagonal B := by
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  intro k
  simp only [diagonal, meanOp_coord, output_coord]
  exact hv.mean _

theorem Ensemble.second (hv : Ensemble v η) (B : I → I → Op R) (x : Vec R) :
    Finset.expect Finset.univ (fun a => ‖output B (v a) x‖^2) ≤
      (1 - η) * ‖diagonal B x‖^2 + η * Finset.expect Finset.univ (fun j => ∑ i, ‖B i j x‖^2) := by
  simp only [EuclideanSpace.norm_sq_eq, output_coord, diagonal, meanOp_coord]
  rw [Finset.expect_sum_comm]
  apply le_trans (sum_le_sum fun k _ => hv.moment (fun i j => B i j x k))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have he : ∀ j, (∑ k, ∑ i, ‖B i j x k‖^2) = ∑ i, ∑ k, ‖B i j x k‖^2 :=
    fun _ => sum_comm
  rw [← Finset.expect_sum_comm]
  simp only [he, le_refl]

theorem output_inner (B : I → I → Op R) (u : I → ℂ) (x y : Vec R) :
    ⟪x, output B u y⟫_ℂ = eval u (fun i j => ⟪x, B i j y⟫_ℂ) := by
  simp only [output, LinearMap.sum_apply, inner_sum, LinearMap.smul_apply,
    inner_smul_right, eval]

theorem Private.marginal {T : I → I → Op (S × J)} (hp : Private T c)
    (hv : Ensemble v η) (a : E) (x : Vec S) :
    ∑ j : J, RCLike.re ⟪place j x, output T (v a) (place j x)⟫_ℂ =
      ∑ j : J, RCLike.re ⟪place j x, diagonal T (place j x)⟫_ℂ ∧
    (∑ j : J, RCLike.re ⟪place j x, output T (v a) (place j x)⟫_ℂ) ≤ c * ‖x‖^2 := by
  obtain ⟨Z,hZ,hT⟩ := hp
  have he : ∀ b : E, ∑ j : J, ⟪place j x, output T (v b) (place j x)⟫_ℂ = ⟪x, Z x⟫_ℂ := by
    intro b
    simp only [output_inner, eval]
    rw [sum_comm]
    have hdiag : ∀ i, ∑ j : J, ∑ k, v b i * conj (v b k) * ⟪place j x, T i k (place j x)⟫_ℂ =
        ((‖v b i‖^2 : ℝ) : ℂ) * ⟪x, Z x⟫_ℂ := by
      intro i
      rw [sum_comm]
      simp only [← mul_sum, hT]
      rw [sum_eq_single i]
      · rw [ite_eq_left rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro k _ hk
        rw [ite_eq_right (Ne.symm hk), mul_zero]
      · simp
    simp only [hdiag, ← sum_mul, ← Complex.ofReal_sum, hv.unit, Complex.ofReal_one, one_mul]
  have hn : Nonempty E := ⟨a⟩
  have hr : ∀ b, (∑ j : J, RCLike.re ⟪place j x, output T (v b) (place j x)⟫_ℂ) =
      RCLike.re ⟪x, Z x⟫_ℂ := fun b => by rw [← map_sum, he]
  rw [hr]
  refine ⟨?_,hZ x⟩
  rw [← hv.first]
  simp only [meanOp_re]
  rw [← Finset.expect_sum_comm]
  simp only [hr, Fintype.expect_const]


end TruthMines.Results.FlatMarginal
