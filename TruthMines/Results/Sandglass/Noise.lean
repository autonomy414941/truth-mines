module

public import TruthMines.Results.Sandglass.Projection

/-!
# Uncertainty of the mask given a member of one family

Conditional on A, inserting an allowed coordinate multiplies the
mask mass by λ times the conditional probability of avoiding that
coordinate in the second family. The lower bound from insertion
odds therefore has an explicit local form.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

namespace Scaled

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {X : Side I A} {Y : Side I B} {t : ℝ} (h : Scaled X Y t)

private theorem normalize_row (a : A) :
    h.mask.mean (fun c ↦ (X.given c).w a) = (Fintype.card A : ℝ)⁻¹ := by
  have hh := h.given_mean (fun a' ↦ if a = a' then 1 else 0)
  have he (p : Law A) : p.mean (fun a' ↦ if a = a' then 1 else 0) = p.w a := by
    simp [Law.mean,mul_ite]
  simp_rw [he] at hh
  exact hh

def rowMask (a : A) : Law (Finset I) where
  w c := h.mask.w c * (X.given c).w a * Fintype.card A
  nonneg c := mul_nonneg (mul_nonneg (h.mask.nonneg _) ((X.given c).nonneg _)) (by positivity)
  total := by
    rw [← sum_mul]
    change h.mask.mean (fun c ↦ (X.given c).w a) * Fintype.card A = 1
    rw [h.normalize_row,inv_mul_cancel₀ (by positivity)]

private theorem row_value (a : A) (c : Finset I) :
    (h.rowMask a).w c = t^c.card * X.raw c a * Y.Z c * Fintype.card A := by
  rw [← X.recover_raw]
  simp only [rowMask,mask]
  ring

theorem exchange (f : A → Finset I → ℝ) :
    (Law.uniform A).mean (fun a ↦ (h.rowMask a).mean (f a)) =
      h.mask.mean (fun c ↦ (X.given c).mean (fun a ↦ f a c)) := by
  simp only [Law.mean,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro a _
  simp only [Law.uniform,rowMask]
  field_simp

def noise := (Law.uniform A).mean (fun a ↦ (h.rowMask a).entropy)

private theorem row_odds (a : A) (i : I) (c : Finset I) (hi : i ∉ c) :
    (h.rowMask a).w (insert i c) =
      (h.rowMask a).w c * (t * off i (X.set a) * Y.missing c i) := by
  rw [h.row_value,h.row_value,card_insert_of_notMem hi,pow_succ,Y.Z_insert]
  simp only [Side.raw,restrict_insert]
  ring

theorem noise_bound :
    (∑ i, h.slice i (fun a b ↦ a * phi (t * b))) ≤ h.noise := by
  have hh (a : A) := (h.rowMask a).odds_lower
    (fun i c ↦ t * off i (X.set a) * Y.missing c i)
    (fun i c ↦ mul_nonneg (mul_nonneg h.pos.le (off_nonneg ..)) (Y.missing_nonneg ..))
    (h.row_odds a)
  refine le_trans (le_of_eq ?_) ((Law.uniform A).mono (fun a _ ↦ hh a))
  rw [Law.sum_mean]
  apply sum_congr rfl
  intro i _
  rw [h.exchange (fun a c ↦ off i c * phi (t * off i (X.set a) * Y.missing c i))]
  apply h.mask.congr
  intro c _
  dsimp only [Side.missing,Law.absent]
  rw [← Law.rmul,← Law.mul]
  apply (X.given c).congr
  intro a _
  by_cases ha : i ∈ X.set a <;> simp [off,ha]

/-- Chain rule comparing the two orders of generating the set and
mask. The hidden entropy here is that of the *first* family. -/
theorem mask_identity :
    log (Fintype.card A) + h.noise = h.mask.entropy + h.flip.hidden := by
  rw [noise]
  have he : (Law.uniform A).mean (fun a ↦ (h.rowMask a).entropy) =
      h.mask.mean (fun c ↦ (X.given c).mean (fun a ↦ -log ((h.rowMask a).w c))) :=
    h.exchange (fun a c ↦ -log ((h.rowMask a).w c))
  rw [he,hidden,h.mask_flip]
  have hh : h.mask.mean (fun c ↦ (X.given c).mean (fun a ↦ -log ((h.rowMask a).w c))) =
      h.mask.entropy + h.mask.mean (fun c ↦ (X.given c).entropy) - log (Fintype.card A) := by
    rw [Law.entropy,← Law.add]
    have key (c : Finset I) (hc : 0 < h.mask.w c) :
        (X.given c).mean (fun a ↦ -log ((h.rowMask a).w c)) =
          -log (h.mask.w c) + (X.given c).entropy - log (Fintype.card A) := by
      calc
        _ = (X.given c).mean (fun a ↦ -log (h.mask.w c) +
            -log ((X.given c).w a) - log (Fintype.card A)) := by
          apply (X.given c).congr
          intro a ha
          rw [rowMask,log_mul (mul_pos hc ha).ne' (by positivity),log_mul hc.ne' ha.ne']
          ring
        _ = _ := by rw [Law.sub,Law.add,Law.const,Law.const]; rfl
    refine (h.mask.congr key).trans ?_
    rw [Law.sub,Law.const]
  rw [hh]
  ring

end Scaled

end TruthMines.Sandglass
