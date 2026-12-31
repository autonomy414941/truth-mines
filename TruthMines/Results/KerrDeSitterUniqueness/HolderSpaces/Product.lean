/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.Inclusion
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Nat.Choose.Sum

/-! # Multiplication estimates on bounded Hölder spaces

The product estimates use the binomial Fréchet derivative bounds and their
two-point version, obtained by applying the same derivative bounds to the
difference of two translated products. The second estimate isolates the
undifferentiated coefficient, as needed for localization of elliptic operators.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped NNReal Topology BigOperators ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two-point version of the usual binomial product derivative estimate. -/
theorem norm_iteratedFDeriv_mul_sub_le {m : ℕ} {f g : E → ℝ}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (x y : E) :
    ‖iteratedFDeriv ℝ m (fun z => f z * g z) x -
      iteratedFDeriv ℝ m (fun z => f z * g z) y‖ ≤
    ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) *
      (‖iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i f y‖ *
          ‖iteratedFDeriv ℝ (m-i) g x‖ +
        ‖iteratedFDeriv ℝ i f y‖ *
          ‖iteratedFDeriv ℝ (m-i) g x - iteratedFDeriv ℝ (m-i) g y‖) := by
  let F : E → ℝ := fun z => f (z + (x-y))
  let G : E → ℝ := fun z => g (z + (x-y))
  have hF : ContDiff ℝ m F := hf.comp (contDiff_id.add contDiff_const)
  have hG : ContDiff ℝ m G := hg.comp (contDiff_id.add contDiff_const)
  have hxy : y + (x-y) = x := by abel
  have hFx (n : ℕ) : iteratedFDeriv ℝ n F y = iteratedFDeriv ℝ n f x := by
    simp only [F, iteratedFDeriv_comp_add_right, hxy]
  have hGx (n : ℕ) : iteratedFDeriv ℝ n G y = iteratedFDeriv ℝ n g x := by
    simp only [G, iteratedFDeriv_comp_add_right, hxy]
  have hp : iteratedFDeriv ℝ m (fun z => F z * G z) y =
      iteratedFDeriv ℝ m (fun z => f z * g z) x := by
    change iteratedFDeriv ℝ m (fun z => (fun z' => f z' * g z') (z+(x-y))) y = _
    exact (iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun z => f z * g z) m (x-y) y).trans
      (congrArg (iteratedFDeriv ℝ m (fun z => f z * g z)) hxy)
  have heq : (fun z => F z * G z - f z * g z) =
      (fun z => (F z-f z)*G z + f z*(G z-g z)) := by
    funext z
    ring
  have hdiff := iteratedFDeriv_sub (hF.mul hG) (hf.mul hg)
  have hadd := iteratedFDeriv_add ((hF.sub hf).mul hG) (hf.mul (hG.sub hg))
  have hdiff' : iteratedFDeriv ℝ m (fun z => F z * G z - f z * g z) y =
      iteratedFDeriv ℝ m (fun z => F z * G z) y -
        iteratedFDeriv ℝ m (fun z => f z * g z) y := congrFun hdiff y
  have hadd' : iteratedFDeriv ℝ m (fun z => (F z-f z)*G z + f z*(G z-g z)) y =
      iteratedFDeriv ℝ m (fun z => (F z-f z)*G z) y +
        iteratedFDeriv ℝ m (fun z => f z*(G z-g z)) y := congrFun hadd y
  rw [← hp, ← hdiff', heq, hadd']
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_iteratedFDeriv_mul_le (hF.sub hf) hG y le_rfl)
    (norm_iteratedFDeriv_mul_le hf (hG.sub hg) y le_rfl)).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ m := by simpa using hi
  have hfi := congrFun (iteratedFDeriv_sub (hF.of_le (show (i : ℕ∞ω) ≤ m by exact_mod_cast hi'))
    (hf.of_le (show (i : ℕ∞ω) ≤ m by exact_mod_cast hi'))) y
  have hgi := congrFun (iteratedFDeriv_sub
    (hG.of_le (show ((m-i : ℕ) : ℕ∞ω) ≤ m by exact_mod_cast Nat.sub_le m i))
    (hg.of_le (show ((m-i : ℕ) : ℕ∞ω) ≤ m by exact_mod_cast Nat.sub_le m i))) y
  rw [show iteratedFDeriv ℝ i (fun z => F z-f z) y =
      iteratedFDeriv ℝ i F y - iteratedFDeriv ℝ i f y from hfi,
    show iteratedFDeriv ℝ (m-i) (fun z => G z-g z) y =
      iteratedFDeriv ℝ (m-i) G y - iteratedFDeriv ℝ (m-i) g y from hgi, hFx, hGx]
  ring

namespace BoundedHolder

open TruthMines.Core.Analysis.HolderSpaces.BoundedHolder

variable {m : ℕ} {α : ℝ≥0}

private theorem mul_bound_data (hα : α ≤ 1) (u v : BoundedHolder E ℝ m α) :
    ContDiff ℝ m (fun x => u x * v x) ∧
    (∀ n : ℕ, n ≤ m → ∀ x : E,
      ‖iteratedFDeriv ℝ n (fun x => u x * v x) x‖ ≤
        4 * 2^m * ‖u‖ * ‖v‖) ∧
    HolderWith (4 * 2^m * ‖u‖₊ * ‖v‖₊) α
      (iteratedFDeriv ℝ m (fun x => u x * v x)) := by
  have hu := (u.norm_le_iff ‖u‖₊).1 le_rfl
  have hv := (v.norm_le_iff ‖v‖₊).1 le_rfl
  simp only [coe_nnnorm] at hu hv
  refine ⟨u.contDiff.mul v.contDiff, ?_, ?_⟩
  · intro n hn x
    refine (norm_iteratedFDeriv_mul_le u.contDiff v.contDiff x
      (by exact_mod_cast hn)).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (‖u‖ * ‖v‖) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ n := by simpa using hi
        have h₁ := hu.1 i (hi'.trans hn) x
        have h₂ := hv.1 (n-i) ((Nat.sub_le _ _).trans hn) x
        rw [mul_assoc]
        gcongr
      _ = (2:ℝ)^n * (‖u‖ * ‖v‖) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
        norm_num
      _ ≤ _ := by
        have hpow : (2:ℝ)^n ≤ 2^m := pow_le_pow_right₀ (by norm_num) hn
        calc
          _ ≤ 2^m * (‖u‖ * ‖v‖) := by gcongr
          _ ≤ _ := by
            have hnn : 0 ≤ (2:ℝ)^m * (‖u‖*‖v‖) := by positivity
            calc
              _ ≤ 4 * (2^m * (‖u‖*‖v‖)) := by linarith
              _ = _ := by ring
  · apply (holderWith_iff_differenceQuotient_le _ α _).2
    intro z
    let x := z.val.1
    let y := z.val.2
    have hr : 0 < dist x y := dist_pos.mpr z.property
    have hp : 0 < dist x y ^ (α:ℝ) := Real.rpow_pos_of_pos hr _
    change ‖((dist x y ^ (α:ℝ))⁻¹) •
      (iteratedFDeriv ℝ m (fun x => u x*v x) x -
        iteratedFDeriv ℝ m (fun x => u x*v x) y)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ hp).2
    refine (norm_iteratedFDeriv_mul_sub_le u.contDiff v.contDiff x y).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) *
          (4*‖u‖*‖v‖ * dist x y ^ (α:ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ m := by simpa using hi
        have h₁ := (iteratedFDeriv_holderWith_lower u hi' hα).dist_le x y
        have h₂ := (iteratedFDeriv_holderWith_lower v (Nat.sub_le m i) hα).dist_le x y
        rw [dist_eq_norm] at h₁ h₂
        push_cast at h₁ h₂
        gcongr
        calc
          _ ≤ (2*‖u‖*dist x y ^ (α:ℝ))*‖v‖ +
              ‖u‖*(2*‖v‖*dist x y ^ (α:ℝ)) := by
            exact add_le_add
              (mul_le_mul h₁ (hv.1 (m-i) (Nat.sub_le _ _) x) (norm_nonneg _) (by positivity))
              (mul_le_mul (hu.1 i hi' y) h₂ (norm_nonneg _) (norm_nonneg _))
          _ = _ := by ring
      _ = _ := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
        push_cast
        ring

/-- Pointwise products of ordinary bounded Hölder functions, with an explicit
norm bound uniform in the input functions. -/
@[no_expose] def mulHolder (hα : α ≤ 1) (u v : BoundedHolder E ℝ m α) :
    BoundedHolder E ℝ m α :=
  ofBound _ (mul_bound_data hα u v).1 (4 * 2^m * ‖u‖₊ * ‖v‖₊)
    (by simpa only [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, NNReal.coe_ofNat]
      using (mul_bound_data hα u v).2.1)
    (mul_bound_data hα u v).2.2

@[simp] theorem mulHolder_apply (hα : α ≤ 1) (u v : BoundedHolder E ℝ m α) (x : E) :
    mulHolder hα u v x = u x * v x := congrFun (coe_ofBound _ _ _ _ _) x

theorem norm_mulHolder_le (hα : α ≤ 1) (u v : BoundedHolder E ℝ m α) :
    ‖mulHolder hα u v‖ ≤ 4 * 2^m * ‖u‖ * ‖v‖ := by
  unfold mulHolder
  simpa only [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, NNReal.coe_ofNat]
    using norm_ofBound_le (fun x => u x * v x) (mul_bound_data hα u v).1
      (4 * 2^m * ‖u‖₊ * ‖v‖₊) _ _

/-- Bounded multiplication by a fixed Hölder coefficient. -/
def mulCLM (hα : α ≤ 1) (u : BoundedHolder E ℝ m α) :
    BoundedHolder E ℝ m α →L[ℝ] BoundedHolder E ℝ m α :=
  ({ toFun := mulHolder hα u
     map_add' := by intro v w; ext x; simp [mul_add]
     map_smul' := by intro r v; ext x; simp [mul_left_comm] } :
    BoundedHolder E ℝ m α →ₗ[ℝ] BoundedHolder E ℝ m α).mkContinuous
      (4 * 2^m * ‖u‖) (norm_mulHolder_le hα u)

@[simp] theorem mulCLM_apply (hα : α ≤ 1) (u v : BoundedHolder E ℝ m α) (x : E) :
    mulCLM hα u v x = u x * v x := mulHolder_apply hα u v x

end BoundedHolder

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
