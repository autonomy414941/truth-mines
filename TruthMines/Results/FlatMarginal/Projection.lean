module

public import TruthMines.Results.FlatMarginal.Averages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The common range of a finite average of projections
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.FlatMarginal

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {I S J E R : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype E] [Fintype R]
variable {η c : ℝ}

def Flat (P : E → Op R) : Prop := ∀ a, (P a).IsSymmetric ∧ P a * P a = P a

variable {P : E → Op R} {x y : Vec R}

omit [Fintype E] in
theorem Flat.proj (hp : Flat P) (a : E) (x : Vec R) : P a (P a x) = P a x := by
  rw [← Module.End.mul_apply, (hp a).2]

omit [Fintype E] in
theorem Flat.energy (hp : Flat P) (a : E) (x : Vec R) :
    RCLike.re ⟪x, P a x⟫_ℂ = ‖P a x‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), (hp a).1, hp.proj]

theorem Flat.average (hp : Flat P) (x : Vec R) :
    RCLike.re ⟪x, Finset.expect Finset.univ P x⟫_ℂ = Finset.expect Finset.univ fun a => ‖P a x‖^2 := by
  rw [meanOp_re]
  simp only [hp.energy]

theorem Flat.symm (hp : Flat P) : (Finset.expect Finset.univ P).IsSymmetric := by
  intro x y
  rw [meanOp_apply, inner_smul_left, sum_inner, meanOp_inner, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, map_inv₀, map_natCast]
  exact congrArg (_ * ·) (sum_congr rfl fun a _ => (hp a).1 x y)

theorem Flat.nonneg (hp : Flat P) (x : Vec R) :
    0 ≤ RCLike.re ⟪x, Finset.expect Finset.univ P x⟫_ℂ := by
  rw [hp.average]
  exact Finset.expect_nonneg fun _ _ => sq_nonneg _

theorem Flat.in_range (hp : Flat P) (a : E) (x : Vec R) :
    P a x ∈ LinearMap.range (Finset.expect Finset.univ P) := by
  have hn : Nonempty E := ⟨a⟩
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range (Finset.expect Finset.univ P)),
    hp.symm.orthogonal_range, Submodule.mem_orthogonal]
  intro y hy
  have h := hp.average y
  rw [LinearMap.mem_ker.mp hy, inner_zero_right, map_zero] at h
  have hz := eq_zero_of_avg_sq_zero (fun b => P b y) h.symm a
  rw [← (hp a).1, hz, inner_zero_left]

theorem Flat.asymmetric (hp : Flat P) (h : ∃ a b, P a ≠ P b) :
    ∃ (a b : E) (x : Vec R), P a (P b x) ≠ P b x := by
  by_contra! hall
  obtain ⟨a,b,hne⟩ := h
  apply hne
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  have he : ∀ y : Vec R, ⟪P a x, y⟫_ℂ = ⟪P b x, y⟫_ℂ := by
    intro y
    calc
      _ = ⟪P b (P a x), y⟫_ℂ := by rw [hall]
      _ = ⟪P b x, y⟫_ℂ := by rw [(hp b).1, (hp a).1, hall, (hp b).1]
  rw [inner_sub_left, he, sub_self]

theorem Flat.extra (hp : Flat P) (h : ∃ a b, P a ≠ P b) :
    ∃ (a : E) (z : Vec R), z ∈ LinearMap.range (Finset.expect Finset.univ P) ∧ ‖z‖ = 1 ∧ P a z = 0 := by
  obtain ⟨a,b,x,hx⟩ := hp.asymmetric h
  let w := P a (P b x) - P b x
  have hw : w ≠ 0 := sub_ne_zero.mpr hx
  refine ⟨a,((‖w‖⁻¹ : ℝ) : ℂ) • w, ?_,?_,?_⟩
  · exact (LinearMap.range (Finset.expect Finset.univ P)).smul_mem _ (Submodule.sub_mem _
      (hp.in_range a _) (hp.in_range b _))
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · rw [map_smul]
    simp only [w, map_sub, hp.proj, sub_self, smul_zero]


end TruthMines.Results.FlatMarginal
