module

public import TruthMines.Results.StrongCancellation.Primitive

/-!
# Entropy of individual letters and projection words

The projection of a sample into a finite product alphabet has
entropy bounded by the sum of its individual projection entropies.
We use its product of marginal laws as a prediction.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.StrongCancellation

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory

variable {Ω Γ Δ : Type} [Fintype Ω] [Fintype Γ] (p : Law Ω)

theorem info_sum (f : Ω → Γ) :
    p.info f = ∑ i, negMulLog (p.cell f i) := by
  rw [Law.info,← p.mean_observe f (fun i ↦ -log (p.cell f i))]
  simp only [Law.mean,Law.observe,negMulLog_def,mul_neg,neg_mul]

theorem info_comp (f : Ω → Γ) (g : Γ → Δ) :
    p.info (fun x ↦ g (f x)) = (p.observe f).info g := by
  have he (z : Δ) : (p.observe f).cell g z = p.cell (fun x ↦ g (f x)) z := by
    have hh := p.mean_observe f (fun i ↦ if g i = z then 1 else 0)
    simpa only [Law.mean,Law.cell,sum_filter,mul_ite,mul_one,mul_zero] using hh
  rw [Law.info,Law.info,Law.mean_observe]
  simp only [he]

variable {I : Type} [Fintype I] {m : I → ℕ}

theorem letters (f : Ω → ∀ i, Fin (m i)) :
    p.info f ≤ ∑ i, p.info (fun a ↦ f a i) := by
  let q (i : I) := p.observe (fun a ↦ f a i)
  have he : ∑ w : (∀ i, Fin (m i)), ∏ i, (q i).w (w i) = 1 := by
    rw [← Fintype.prod_sum (fun i ↦ (q i).w)]
    exact prod_eq_one fun i _ ↦ (q i).total
  have hp (a : Ω) (ha : 0 < p.w a) (i : I) : 0 < (q i).w (f a i) :=
    p.cell_pos _ ha
  refine (p.code f _ (fun _ ↦ prod_nonneg fun i _ ↦ (q i).nonneg _) he.le
    (fun a ha ↦ prod_pos fun i _ ↦ hp a ha i)).trans_eq ?_
  unfold Law.info
  rw [← p.sum_mean univ (fun a i ↦ -log (p.cell (fun b ↦ f b i) (f a i)))]
  apply p.congr
  intro a ha
  rw [log_prod (fun i _ ↦ (hp a ha i).ne'),sum_neg_distrib]
  rfl


end TruthMines.Results.StrongCancellation
