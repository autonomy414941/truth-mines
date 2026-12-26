module

public import TruthMines.Results.SwapComposition.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Replace an arbitrary edge witness by two product branches of equal mass. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.SwapComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {A B Q E T J : Type} [Fintype A] [Fintype B] [Fintype Q] [Fintype E]
  [Fintype T] [Fintype J]

theorem record_unit [Nonempty B] (r : Vec B) :
    ∃ u : Vec B, ‖u‖ = 1 ∧ ⟪u,r⟫_ℂ = (‖r‖ : ℂ) := by
  by_cases h : r = 0
  · subst r
    let i := Classical.arbitrary B
    exact ⟨EuclideanSpace.single i 1, by simp, by simp⟩
  have h' : (‖r‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  refine ⟨(‖r‖ : ℂ)⁻¹ • r, ?_, ?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
  change (starRingEnd ℂ) (‖r‖ : ℂ)⁻¹ * (‖r‖ : ℂ)^2 = _
  rw [map_inv₀, Complex.conj_ofReal, pow_two, ← mul_assoc, inv_mul_cancel₀ h', one_mul]

private theorem overlap_bound (p : ℝ) (hp : 0 ≤ p) :
    1 - Real.sqrt 2 * p ≤ 2 * max 0 (1/2 - p^2) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases h : 1 ≤ Real.sqrt 2 * p
  · exact (sub_nonpos.mpr h).trans (by positivity)
  have ha : 0 ≤ Real.sqrt 2 * p := by positivity
  have hb := mul_le_mul_of_nonneg_left (not_le.mp h).le ha
  rw [← pow_two, mul_pow, hs, mul_one] at hb
  linarith [le_max_right (0:ℝ) (1/2-p^2)]

private theorem repair_distance {x y w : Vec A} (p q : ℝ)
    (hw : ‖w‖ = 1) (hl : ‖half • (x+y)‖ = 1)
    (hx : ⟪x,w⟫_ℂ = ↑p) (hy : ⟪y,w⟫_ℂ = ↑q) :
    ‖half • (x+y) - w‖^2 =
    (1 - Real.sqrt 2 * p) + (1 - Real.sqrt 2 * q) := by
  have he : RCLike.re ⟪half • (x+y),w⟫_ℂ = (Real.sqrt 2)⁻¹ * (p+q) := by
    rw [inner_smul_left, inner_add_left, hx, hy]
    change ((starRingEnd ℂ) half * _).re = _
    have hinv : half = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv _).symm
    rw [hinv,Complex.conj_ofReal,← Complex.ofReal_add,← Complex.ofReal_mul,Complex.ofReal_re]
  have ht : (2:ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    rw [← div_eq_mul_inv, div_eq_iff (show (Real.sqrt 2) ≠ 0 by positivity),
      Real.mul_self_sqrt (by norm_num)]
  rw [norm_sub_sq (𝕜 := ℂ), hl, hw, he, ← mul_assoc, ht]
  ring

def balanced (v : Letter J → Vec A) (j : J) (u z : Vec B) : Vec (A × B) :=
  half • (prodVec (v none) u + prodVec (v (some j)) z)

omit [Fintype J] in
theorem balanced_unit {v : Letter J → Vec A} (hv : Orthonormal ℂ v)
    (j : J) {u z : Vec B} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
    ‖balanced v j u z‖ = 1 := by
  apply equal_norm
  · rw [prod_norm, hv.norm_eq_one, hu, mul_one]
  · rw [prod_norm, hv.norm_eq_one, hz, mul_one]
  rw [prod_inner, orthonormal_iff_ite.mp hv none (some j)]
  simp

/-- The preparation may depend on both labels and leak the entire branch.
The only price of repair is the deficit in the measured masses. -/
theorem repair [Nonempty B] {v : Letter J → Vec A} (hv : Orthonormal ℂ v)
    (b : Bool) (j : J) (w : Vec (A × B)) (hw : ‖w‖ = 1) :
    ∃ u z : Vec B, ‖u‖ = 1 ∧ ‖z‖ = 1 ∧
      ‖balanced v j u z - w‖ ^ 2 ≤ 2 * missing v w b j := by
  obtain ⟨u,hu,h₁⟩ := record_unit (record (v none) w)
  obtain ⟨z,hz,h₂⟩ := record_unit (record (v (some j)) w)
  refine ⟨u,z,hu,hz,?_⟩
  rw [← record_inner] at h₁ h₂
  unfold balanced
  rw [repair_distance _ _ hw (balanced_unit hv j hu hz) h₁ h₂]
  simp only [missing, pair_first, pair_second, mul_add]
  unfold prob
  exact add_le_add (overlap_bound _ (norm_nonneg _)) (overlap_bound _ (norm_nonneg _))

end TruthMines.Results.SwapComposition
