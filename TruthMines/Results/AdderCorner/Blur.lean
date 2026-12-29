module

public import TruthMines.Results.AdderCorner.Weight

/-!
# Smoothing a projection

For a fixed mask, count the words agreeing with a given one on the
mask, allowing a multiplicative factor exp(−r) for every disagreement.
This count dominates the exact fiber size and its logarithm changes by
at most r if we toggle one coordinate of the mask.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Finset Function Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {I B : Type} [Fintype I] [Fintype B] [Nonempty B]
  (Y : B → Word I) (r : ℝ)

/-- The mismatch penalty on one coordinate of the projected words. -/
def fee (s u v : Bool) : ℝ := if (u && s) = (v && s) then 0 else r

def blur (s : Word I) (b : B) : ℝ :=
  ∑ c, exp (-(∑ i, fee r (s i) (Y c i) (Y b i)))

theorem blur_pos (s : Word I) (b : B) : 0 < blur Y r s b :=
  sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty

private theorem cell_le (s : Word I) (b : B) :
    (Law.uniform B).cell (mask univ s ∘ Y) (mask univ s (Y b)) ≤
      (Fintype.card B : ℝ)⁻¹ * blur Y r s b := by
  rw [Law.cell,sum_filter,blur,mul_sum]
  apply sum_le_sum
  intro c _
  split
  · rename_i h
    have he (i : I) : fee r (s i) (Y c i) (Y b i) = 0 := by
      have hh := congrFun h i
      simp only [comp_apply,mask,restrict_univ] at hh
      simp [fee,hh]
    simp [he,Law.uniform]
  · positivity

theorem projection_lower :
    log (Fintype.card B) ≤ potential Y (Law.uniform B) univ +
      (fair I).mean (fun s ↦ (Law.uniform B).mean (fun b ↦ log (blur Y r s b))) := by
  unfold potential
  rw [← Law.add]
  apply Law.le_mean
  intro s _
  rw [Law.info,← Law.add]
  apply Law.le_mean
  intro b hb
  have hh := log_le_log ((Law.uniform B).cell_pos (mask univ s ∘ Y) hb) (cell_le Y r s b)
  rw [log_mul (by positivity) (blur_pos Y r s b).ne',log_inv] at hh
  linarith only [hh]

def parity (x y : Word I) : Word I := fun i ↦ x i ^^ y i

theorem parity_fair (y : Word I) (f : Word I → ℝ) :
    (fair I).mean (fun x ↦ f (parity x y)) = (fair I).mean f := by
  have ht : Involutive (fun x ↦ parity x y) := by
    intro x
    funext i
    simp [parity]
  exact uniform_equiv ⟨fun x ↦ parity x y,fun x ↦ parity x y,ht,ht⟩ f

theorem blur_changes (hr : 0 ≤ r) (b : B) :
    BoundedChanges r (fun x ↦ log (blur Y r (parity x (Y b)) b)) := by
  apply log_changes (fun c i z ↦ fee r (z ^^ Y b i) (Y c i) (Y b i))
  intro c i u v
  unfold fee
  split_ifs <;> linarith only [hr]

end TruthMines.AdderCorner
