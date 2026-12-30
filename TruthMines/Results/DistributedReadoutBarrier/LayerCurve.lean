module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Coherent
public import TruthMines.Results.DistributedReadoutBarrier.LayerFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiate the scalar sum of block evolutions and identify its derivative as the two energies. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier.Layer
noncomputable section

open NormedSpace Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {T : ι → κ → E →L[ℂ] E} {x : ι → E} {y : κ → E} {m : ℝ}
  {A : ι → E →L[ℂ] E} {B : κ → E →L[ℂ] E}

@[expose] public def curve (T : ι → κ → E →L[ℂ] E) (x : ι → E) (y : κ → E)
    (A : ι → E →L[ℂ] E) (B : κ → E →L[ℂ] E) (z : ℂ) : ℂ :=
  ∑ i, ∑ j, ⟪x i, exp (z • (-(A i + B j))) (T i j (y j))⟫_ℂ

private theorem entry (H : EndE) (u v : E) (z : ℂ) :
    HasDerivAt (fun w : ℂ => ⟪u, exp (w • H) v⟫_ℂ)
      ⟪u, (exp (z • H) * H) v⟫_ℂ z := by
  let L := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ E v)
  exact L.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const H z)

public theorem regular : Differentiable ℂ (curve T x y A B) := by
  intro z
  unfold curve
  exact (HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum
    (fun j _ => entry (-(A i + B j)) (x i) (T i j (y j)) z))).differentiableAt

omit [CompleteSpace E] in
public theorem initial (h : Transition T x y m) : (curve T x y A B 0).re = m := by
  have hi (i : ι) : ∑ j, ⟪x i, T i j (y j)⟫_ℂ = (↑‖x i‖:ℂ)^2 := by
    rw [← inner_sum]
    change ⟪x i, mix T y i⟫_ℂ = _
    rw [h.row, inner_self_eq_norm_sq_to_K]
    rfl
  simp only [curve, zero_smul, exp_zero, one_apply_eq_self, hi,
    Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, h.left]

public theorem tangent (h : Transition T x y m) (hc : ∀ i j, Commute (T i j) (B j)) :
    ∃ w, HasDerivAt (curve T x y A B) w 0 ∧ w.re = -(total A x + total B y) := by
  refine ⟨_, HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum
    (fun j _ => entry (-(A i + B j)) (x i) (T i j (y j)) 0)), ?_⟩
  have ha (i : ι) : ∑ j, ⟪x i, A i (T i j (y j))⟫_ℂ = ⟪x i, A i (x i)⟫_ℂ := by
    rw [← inner_sum, ← map_sum]
    change ⟪x i, A i (mix T y i)⟫_ℂ = _
    rw [h.row]
  have hb (j : κ) : ∑ i, ⟪x i, B j (T i j (y j))⟫_ℂ = ⟪y j, B j (y j)⟫_ℂ := by
    have he (i : ι) : B j (T i j (y j)) = T i j (B j (y j)) :=
      DFunLike.congr_fun (hc i j).eq.symm (y j)
    simp only [he, h.col]
  simp only [zero_smul, exp_zero, one_mul, neg_apply, add_apply, inner_neg_right, inner_add_right,
    sum_neg_distrib, sum_add_distrib, ha]
  rw [sum_comm (f := fun i j => ⟪x i, B j (T i j (y j))⟫_ℂ)]
  simp only [hb, Complex.neg_re, Complex.add_re, Complex.re_sum, total]

end
end TruthMines.Results.DistributedReadoutBarrier.Layer
