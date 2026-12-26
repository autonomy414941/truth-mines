module

public import TruthMines.Results.SwapComposition.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Product vectors, records, and normalized equal superpositions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.SwapComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {A B Q E T J : Type} [Fintype A] [Fintype B] [Fintype Q] [Fintype E]
  [Fintype T] [Fintype J]

omit [Fintype A] [Fintype B] in
theorem prod_apply (x : Vec A) (u : Vec B) (a : A) (b : B) :
    prodVec x u (a,b) = x a * u b := rfl

theorem prod_inner (x y : Vec A) (u z : Vec B) :
    ⟪prodVec x u, prodVec y z⟫_ℂ = ⟪x,y⟫_ℂ * ⟪u,z⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, prod_apply,
    map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem prod_norm (x : Vec A) (u : Vec B) :
    ‖prodVec x u‖ = ‖x‖ * ‖u‖ := by
  have hs : ‖prodVec x u‖^2 = (‖x‖ * ‖u‖)^2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [prod_apply, norm_mul, mul_pow, Finset.sum_mul, Finset.mul_sum]
    exact sum_comm
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hs

theorem record_inner (x : Vec A) (u : Vec B) (w : Vec (A × B)) :
    ⟪prodVec x u, w⟫_ℂ = ⟪u, record x w⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, sum_comm, PiLp.inner_apply u]
  apply sum_congr rfl
  intro j _
  change _ = ⟪u j, ⟪x, slice w j⟫_ℂ⟫_ℂ
  rw [RCLike.inner_apply, PiLp.inner_apply, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [RCLike.inner_apply, prod_apply, map_mul]
  change _ = w (i,j) * _ * _
  ring

omit [Fintype B] in
theorem record_prod (x y : Vec A) (u : Vec B) :
    record x (prodVec y u) = ⟪x,y⟫_ℂ • u := by
  ext i
  change ⟪x,slice (prodVec y u) i⟫_ℂ = ⟪x,y⟫_ℂ * u i
  have h : slice (prodVec y u) i = u i • y := by
    ext j
    exact mul_comm _ _
  rw [h,inner_smul_right,mul_comm]

omit [Fintype B] in
theorem record_add (v : Vec A) (x y : Vec (A × B)) :
    record v (x+y) = record v x + record v y := by
  ext i
  exact inner_add_right v (slice x i) (slice y i)

omit [Fintype B] in
theorem record_smul (c : ℂ) (v : Vec A) (x : Vec (A × B)) :
    record v (c • x) = c • record v x := by
  ext i
  exact inner_smul_right v (slice x i) c

omit [Fintype J] in
theorem prod_on {v : J → Vec A} (hv : Orthonormal ℂ v) {u : Vec B} (hu : ‖u‖ = 1) :
    Orthonormal ℂ (fun i => prodVec (v i) u) := by
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  rw [prod_inner, inner_self_eq_norm_sq_to_K, hu, hv]
  simp

def half : ℂ := (↑(Real.sqrt 2) : ℂ)⁻¹

theorem half_norm : ‖half‖ = (Real.sqrt 2)⁻¹ := by
  simp [half,Complex.norm_real,abs_of_nonneg]

theorem half_sq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem equal_norm {x y : Vec A} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ⟪x,y⟫_ℂ = 0) :
    ‖half • (x+y)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_smul, mul_pow, half_norm, half_sq, norm_add_sq (𝕜 := ℂ), h, hx, hy]
  norm_num

theorem atom_on (J : Type) [Fintype J] : Orthonormal ℂ (atom (J := J)) :=
  EuclideanSpace.orthonormal_single

end TruthMines.Results.SwapComposition
