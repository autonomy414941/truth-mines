module

public import TruthMines.Results.AdderCorner.Blur

/-!
# Keeping the message in a random half of the coordinates

For each reference word in the second codebook, assign weight one
to a blank or a matching bit of the difference, and exp(−r) to the
remaining symbol. Injectivity bounds the sum by (2+exp(−r))^n.
The comparison of means transfers from the masks given by differences
to uniform masks. Nothing here assumes independent bits of either code.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Finset Function Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
  {X : A → Word I} {Y : B → Word I} (h : Decodes X Y) (r : ℝ)

private theorem product_mean [Nonempty A] [Nonempty B] (f : A × B → ℝ) :
    (Law.uniform (A × B)).mean f =
      (Law.uniform B).mean (fun b ↦ (Law.uniform A).mean (fun a ↦ f (a,b))) := by
  simp only [Law.mean,Law.uniform,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,
    Fintype.sum_prod_type,mul_sum,← mul_assoc]
  exact sum_comm

include h

private theorem fixed (y : Word I) :
    (∑ a, ∑ b, exp (-(∑ i, fee r (parity (X a) (Y b) i) (y i) (Y b i)))) ≤
      (2 + exp (-r)) ^ Fintype.card I := by
  let w (i : I) (z : Option Bool) : ℝ := if z = some (!y i) then exp (-r) else 1
  have he (i : I) (u v : Bool) : exp (-fee r (u ^^ v) (y i) v) = w i (diff u v) := by
    cases u <;> cases v <;> cases hy : y i <;> simp [fee,w,diff,hy]
  have hw (i : I) : ∑ z, w i z = 2 + exp (-r) := by
    cases hy : y i <;> simp [Fintype.sum_option,w,hy] <;> ring
  refine Eq.trans_le ?_ (h.pack w (by intro i z; unfold w; split <;> positivity) _ hw)
  apply sum_congr rfl
  intro a _
  exact sum_congr rfl fun b _ ↦ by
    rw [← sum_neg_distrib,Real.exp_sum]
    exact prod_congr rfl fun i _ ↦ he i _ _

private theorem total_blur :
    (∑ z : A × B, blur Y r (parity (X z.1) (Y z.2)) z.2) ≤
      Fintype.card B * (2 + exp (-r)) ^ Fintype.card I := by
  unfold blur
  rw [sum_comm]
  have hh := sum_le_sum (s := univ) (fun b _ ↦ fixed h r (Y b))
  simpa only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul] using hh

variable [Nonempty A] [Nonempty B]

private theorem mean_blur :
    (Law.uniform B).mean (fun b ↦ (Law.uniform A).mean
      (fun a ↦ log (blur Y r (parity (X a) (Y b)) b))) + log (Fintype.card A) ≤
      Fintype.card I * log (2 + exp (-r)) := by
  have hh := log_mean (fun z : A × B ↦ blur_pos Y r (parity (X z.1) (Y z.2)) z.2)
    (total_blur h r)
  rw [product_mean,Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow] at hh
  linarith only [hh]

theorem keeps_projection (hr : 0 ≤ r) {t : ℝ} (ht : 0 < t) :
    log (Fintype.card B) + log (Fintype.card A) ≤ potential Y (Law.uniform B) univ +
      Fintype.card I * log (2 + exp (-r)) +
      t * (Fintype.card I * log 2 - log (Fintype.card A)) + Fintype.card I * r^2/(8*t) := by
  have hh := (Law.uniform B).mono (fun b _ ↦ transfer X h.first ht (blur_changes Y r hr b))
  have he (b : B) := parity_fair (Y b) (fun s ↦ log (blur Y r s b))
  simp_rw [he] at hh
  rw [Law.add,Law.add,Law.const,Law.const] at hh
  have hl := projection_lower Y r
  rw [exchange (fair I) (Law.uniform B) (fun s b ↦ log (blur Y r s b))] at hl
  linarith only [hl,hh,mean_blur h r]

end TruthMines.AdderCorner
