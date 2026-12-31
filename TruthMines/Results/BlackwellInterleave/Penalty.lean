module

public import TruthMines.Results.BlackwellInterleave.Splits

/-!
# Restricting a source

At a given view the conditional log-count drops by a nonnegative amount
under an injective restriction. Its mean drop decreases when the view is
refined. We use the finite log-sum inequality in the latter step.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical

open Sharp
open TruthMines.Core.InformationTheory.UniformAverage

variable {W Ω X Y : Type} [Fintype W] [Fintype Ω]

def dropAt (x : Ω → X) (e : W → Ω) (w : W) :=
  logCount x (e w) - logCount (x ∘ e) w

theorem dropAt_nonneg (x : Ω → X) {e : W → Ω} (he : Function.Injective e) (w : W) :
    0 ≤ dropAt x e w := by
  apply sub_nonneg.mpr
  apply log_le_log (count_pos _ _)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn e
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  · exact he.injOn

private theorem sum_count [Fintype X] (x : Ω → X) (g : X → ℝ) :
    ∑ w, g (x w) = ∑ a, count x a * g a := by
  rw [← Fintype.sum_fiberwise x (fun w ↦ g (x w))]
  apply sum_congr rfl
  intro a _
  have hh (w : {w // x w = a}) := w.property
  simp_rw [hh,count_eq]
  rw [sum_const,card_univ,nsmul_eq_mul]

private theorem sum_div_count [Fintype X] (x : Ω → X) (g : X → ℝ) (hg : ∀ a, 0 ≤ g a) :
    ∑ w, g (x w) / count x (x w) ≤ ∑ a, g a := by
  rw [sum_count x (fun a ↦ g a / count x a)]
  apply sum_le_sum
  intro a _
  rcases (count x a).eq_zero_or_pos with h|h
  · simpa [h] using hg a
  · exact (mul_div_cancel₀ _ (by positivity : (count x a : ℝ) ≠ 0)).le

private def ratio (x : Ω → X) (e : W → Ω) (w : W) :=
  (count x (x (e w)) : ℝ) / count (x ∘ e) (x (e w))

private theorem ratio_pos (x : Ω → X) (e : W → Ω) (w : W) :
    0 < ratio x e w := div_pos (count_pos _ _) (count_pos (x ∘ e) _)

private theorem sum_ratio [Fintype X] [Fintype Y] (y : Ω → Y) (x : Ω → X)
    (e : W → Ω) : ∑ w, ratio (both y x) e w / ratio x e w ≤ mass W := by
  let g (a : X) := (count (x ∘ e) a : ℝ) / count x a
  let z := both y x
  have hh : ∑ a, (count z a * g a.2) ≤ mass W := by
    rw [← sum_count z (fun a ↦ g a.2)]
    change ∑ w, g (x w) ≤ mass W
    apply (sum_div_count x (fun a ↦ (count (x ∘ e) a : ℝ)) (by intros; positivity)).trans
    simpa [mass] using (sum_count (x ∘ e) (fun _ ↦ 1)).symm.le
  refine le_trans ?_ ((sum_div_count (z ∘ e) (fun a ↦ count z a * g a.2)
    (by intro a; unfold g; positivity)).trans hh)
  apply sum_le_sum
  intro w _
  apply le_of_eq
  simp only [Function.comp_apply,ratio,z,both,g,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

variable [Nonempty W]

theorem dropAt_refine [Fintype X] [Fintype Y] (y : Ω → Y) (x : Ω → X)
    (e : W → Ω) : avg (dropAt (both y x) e) ≤ avg (dropAt x e) := by
  have hl (f : Ω → X) (w : W) : log (ratio f e w) = dropAt f e w :=
    log_div (count_pos _ _).ne' (count_pos (f ∘ e) w).ne'
  have hz (w : W) : log (ratio (both y x) e w) = dropAt (both y x) e w :=
    log_div (count_pos _ _).ne' (count_pos (both y x ∘ e) w).ne'
  have hb (w : W) : dropAt (both y x) e w - dropAt x e w ≤
      ratio (both y x) e w / ratio x e w - 1 := by
    rw [← hl,← hz,← log_div (ratio_pos _ _ _).ne' (ratio_pos _ _ _).ne']
    exact log_le_sub_one_of_pos (div_pos (ratio_pos _ _ _) (ratio_pos _ _ _))
  apply le_of_mul_le_mul_left _ (mass_pos W)
  rw [Fintype.card_mul_expect,Fintype.card_mul_expect]
  have hs := sum_le_sum (s := univ) (fun w _ ↦ hb w)
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
  have hh := sum_ratio y x e
  unfold mass at hh
  linarith

theorem dropAt_bound [Fintype X] (x : Ω → X) (e : W → Ω) :
    avg (dropAt x e) ≤ log (mass Ω) - log (mass W) := by
  let t (_ : Ω) := ()
  have he : dropAt (both x t) e = dropAt x e := by
    have h₁ : logCount (both x t) = logCount x :=
      logCount_equiv (by intros; simp [both,t])
    have h₂ : logCount (both x t ∘ e) = logCount (x ∘ e) :=
      logCount_equiv (by intros; simp [both,t])
    funext w
    simp only [dropAt,h₁,h₂]
  have ht : dropAt t e = fun _ ↦ log (mass Ω) - log (mass W) := by
    funext w
    simp [dropAt,logCount,count,t,mass]
  simpa only [he,ht,avg_const] using dropAt_refine x t e

end TruthMines.BMC.Corner.Interleave
