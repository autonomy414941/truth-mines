module

public import TruthMines.Results.BlackwellSharp.Tickets

/-!
# Entropy of a hidden index of a uniform sample

The index itself may have an arbitrary distribution. We track its
conditional entropy after a common observation. This is the resource
used up by successive queries.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {R J I : Type} [Fintype R]

def H (j : R → J) := log (mass R) - avg (logCount j)

def posterior (j : R → J) (f : R → I) (i : I) := H (piece f i j)

theorem H.inst {Δ : Type} {s₁ s₂ : Fintype Δ} (j : Δ → J) :
    @H Δ J s₁ j = @H Δ J s₂ j := by rw [Subsingleton.elim s₁ s₂]

theorem H.uniform {j : R → J} (hj : Function.Injective j) : H j = log (mass R) := by
  have he : logCount j = fun _ ↦ 0 := by
    funext w
    rw [logCount,count_inj hj]
    norm_num
  simp [H,he]

theorem H.same {j : R → J} {i : R → I} (h : ∀ a b, i a = i b ↔ j a = j b) :
    H i = H j := by rw [H,H,logCount_equiv h]

theorem count_eq (f : R → I) (i : I) :
    (count f i : ℝ) = mass {w // f w = i} := by
  simp [count,mass,Fintype.card_subtype]

variable [Nonempty R]

theorem H.upper [Fintype J] (j : R → J) : H j ≤ log (mass J) := by
  have : Nonempty J := Nonempty.map j inferInstance
  let m := mass R / mass J
  have hm : 0 < m := div_pos (mass_pos R) (mass_pos J)
  have he : (∑ w, m / count j (j w)) ≤ mass R := by
    rw [← Fintype.sum_fiberwise j (fun w ↦ m / count j (j w))]
    calc
      _ ≤ ∑ _ : J, m := by
        apply sum_le_sum
        intro z _
        have hh (w : {w // j w = z}) := w.property
        simp_rw [hh,count_eq]
        rw [sum_const,card_univ,nsmul_eq_mul]
        cases isEmpty_or_nonempty {w // j w = z} with
        | inl hem => simpa [mass] using hm.le
        | inr hn => exact (mul_div_cancel₀ _ (mass_pos {w // j w = z}).ne').le
      _ = mass R := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_div_cancel₀ _ (mass_pos J).ne'
  have hb (w : R) : log m - logCount j w ≤ m / count j (j w) - 1 := by
    rw [logCount,← log_div hm.ne' (count_pos j w).ne']
    exact log_le_sub_one_of_pos (div_pos hm (count_pos j w))
  have hs := sum_le_sum (s := univ) (fun w _ ↦ hb w)
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    mul_one] at hs
  have hlog : log m = log (mass R) - log (mass J) :=
    log_div (mass_pos R).ne' (mass_pos J).ne'
  rw [hlog] at hs
  unfold H
  apply le_of_mul_le_mul_left _ (mass_pos R)
  rw [mul_sub,Fintype.card_mul_expect]
  unfold mass at *
  linarith

theorem H.extra [Fintype I] [Nonempty I] (j : R → J) : H (forget I j) = H j := by
  have hc : logCount (forget I j) = logCount (Prod.map j (fun _ : I ↦ ())) := by
    apply logCount_equiv
    intro a b
    simp [forget,Prod.map]
  have hi : logCount (fun _ : I ↦ ()) = fun _ ↦ log (mass I) := by
    funext w
    simp [logCount,count,mass]
  rw [H,H,hc,avg_logCount_product,hi,avg_const,mass_prod,
    log_mul (mass_pos R).ne' (mass_pos I).ne']
  ring

theorem H.chain [Fintype I] (j : R → J) (f : R → I) :
    avg (posterior j f ∘ f) = H j + avg (surprise f j) - H f := by
  have hl : (∑ i, portion (fun w ↦ f w = i) * avg (logCount (piece f i j))) =
      avg (logCount j) - avg (surprise f j) := by
    apply mul_left_cancel₀ (mass_pos R).ne'
    rw [mul_sum,mul_sub,Fintype.card_mul_expect,Fintype.card_mul_expect]
    simp_rw [← mul_assoc,mass_portion,Fintype.card_mul_expect]
    exact sum_logCount f j
  have hc : (fun i ↦ log (mass {w // f w = i})) ∘ f = logCount f := by
    funext w
    rw [logCount,count_eq]
    rfl
  rw [← portion_average]
  unfold posterior H
  simp_rw [mul_sub,sum_sub_distrib,hl]
  rw [portion_average,hc]
  ring

theorem H.loss [Fintype I] (j : R → J) (f : R → I) :
    H j - log (mass I) + avg (surprise f j) ≤ avg (posterior j f ∘ f) := by
  rw [H.chain]
  linarith [H.upper f]

theorem H.loss_bit (j : R → J) (f : R → Bool) :
    H j - log 2 ≤ avg (posterior j f ∘ f) := by
  have hh := H.loss j f
  rw [show mass Bool = 2 by simp [mass]] at hh
  linarith [avg_nonneg (surprise_nonneg f j)]

end TruthMines.BMC.Corner.Sharp
