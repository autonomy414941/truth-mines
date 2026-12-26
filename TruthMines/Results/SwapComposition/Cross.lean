module

public import TruthMines.Results.SwapComposition.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Expansion of an interference term in the q-dimensional readout. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.SwapComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {A B Q E T J : Type} [Fintype A] [Fintype B] [Fintype Q] [Fintype E]
  [Fintype T] [Fintype J]

/-- Matrix of the transition after tracing out the unread subsystem. -/
def kernel (x y : Vec (Q × E)) : Matrix Q Q ℂ :=
  Matrix.of fun i j => ∑ e, y (j,e) * star (x (i,e))

theorem kernel_symm (x y : Vec (Q × E)) : hsNormSq (kernel y x) = hsNormSq (kernel x y) := by
  unfold hsNormSq
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : kernel y x j i = star (kernel x y i j) := by
    simp only [kernel, Matrix.of_apply, star_sum, star_mul, star_star]
  rw [h,norm_star]

def basisVec (i : Q) : Vec Q := EuclideanSpace.single i 1

theorem basis_on (Q : Type) [Fintype Q] : Orthonormal ℂ (basisVec (Q := Q)) :=
  EuclideanSpace.orthonormal_single

omit [Fintype B] in
theorem expand (x : Vec Q) (u : Vec B) :
    prodVec x u = ∑ i, x i • prodVec (basisVec i) u := by
  ext ⟨j,b⟩
  change _ = (WithLp.linearEquiv 2 ℂ (Q × B → ℂ)) (∑ i, x i • prodVec (basisVec i) u) (j,b)
  rw [map_sum,Finset.sum_apply]
  simp [prod_apply, basisVec, EuclideanSpace.single, PiLp.single_apply]

namespace Tester

variable (H : Tester A B Q E T) (t : T)

def compress (u z : Vec B) : Matrix Q Q ℂ :=
  Matrix.of fun i j => ⟪prodVec (basisVec i) u, H.op t (prodVec (basisVec j) z)⟫_ℂ

theorem compress_sq {u z : Vec B} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
    hsNormSq (H.compress t u z) ≤ (Fintype.card Q : ℝ) := by
  unfold hsNormSq
  rw [sum_comm]
  calc
    _ ≤ ∑ _j : Q, (1:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      have hp := (prod_on (basis_on Q) hu).sum_inner_products_le (s := univ)
        (H.op t (prodVec (basisVec j) z))
      apply hp.trans
      have h := H.contract t (prodVec (basisVec j) z)
      rw [prod_norm, (basis_on Q).norm_eq_one, hz, mul_one] at h
      simpa using pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by simp

private theorem entry_expansion (x y : Vec Q) (u z : Vec B) :
    ⟪prodVec x u, H.op t (prodVec y z)⟫_ℂ =
      ∑ i, ∑ j, (y j * star (x i)) * H.compress t u z i j := by
  rw [expand x u, expand y z, map_sum,sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_smul,inner_smul_left,inner_smul_right,compress,Matrix.of_apply,Complex.star_def]
  ring

theorem cross_form (x y : Vec A) (u z : Vec B) :
    H.form t (prodVec x u) (prodVec y z) =
      ∑ i, ∑ j, kernel (H.read t x) (H.read t y) i j * H.compress t u z i j := by
  simp only [form, observed_prod, entry_expansion, kernel, Matrix.of_apply, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

private theorem hs_bound (M N : Matrix Q Q ℂ) :
    ‖∑ i, ∑ j, M i j * N i j‖ ≤ Real.sqrt (hsNormSq M) * Real.sqrt (hsNormSq N) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Q × Q))
    (fun p => ‖M p.1 p.2‖) (fun p => ‖N p.1 p.2‖)
  simp only [Fintype.sum_prod_type] at h
  apply le_trans (norm_sum_le _ _)
  refine le_trans (sum_le_sum fun i _ => norm_sum_le _ _) ?_
  simp only [norm_mul]
  exact h

/-- The private vectors may depend arbitrarily on both letters. -/
theorem interference (x y : Vec A) {u z : Vec B} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
    ‖H.form t (prodVec x u) (prodVec y z)‖ ≤
    Real.sqrt (hsNormSq (kernel (H.read t x) (H.read t y))) * Real.sqrt (Fintype.card Q) := by
  rw [cross_form]
  exact (hs_bound _ _).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (H.compress_sq t hu hz)) (Real.sqrt_nonneg _))

end Tester

end TruthMines.Results.SwapComposition
