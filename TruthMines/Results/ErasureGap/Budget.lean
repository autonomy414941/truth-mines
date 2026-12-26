module

public import TruthMines.Results.ErasureGap.Information
public import TruthMines.Results.ErasureGap.Masks

/-!
# Expected number of exceptional symbols in a pair of words
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

open TruthMines.Core.InformationTheory

variable {A B C I : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

private theorem uniform_sum (f : A → ℝ) (g : B → ℝ) :
    (Law.uniform (A × B)).mean (fun z ↦ f z.1 + g z.2) =
    (Law.uniform A).mean f + (Law.uniform B).mean g := by
  trans (Law.uniform A).mean (fun a ↦ (Law.uniform B).mean (fun b ↦ f a + g b))
  · simp only [Law.mean,Law.uniform,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [mul_inv]; ring
  simp only [Law.add,Law.const]

theorem exception_mean {l r : C} (hl : l ≠ r) (f : A → C) :
    (Law.uniform A).mean (fun a ↦ exception l r (f a)) = 1 - mass f l - mass f r := by
  have he (c : C) :
      (Law.uniform A).mean (fun a ↦ if f a = c then 1 else 0) = mass f c := by
    simp [Law.mean,mass,Law.cell,sum_filter]
  rw [← he l,← he r,← (Law.uniform A).const 1,← Law.sub,← Law.sub]
  apply Law.congr
  intro a _
  by_cases h : f a = l
  · simp [exception,h,hl]
  by_cases k : f a = r <;> simp [exception,h,k,hl.symm]

variable [Fintype C] [Nontrivial C]

theorem choose_letters (f : A → C) (g : B → C) :
    ∃ l r, (Law.uniform (A × B)).mean
      (fun z ↦ exception l r (f z.1) + exception l r (g z.2)) ≤
      31.25 * (ceiling - agreement (mass f) (mass g)) := by
  obtain ⟨l,r,hl,hh⟩ := entropy_stability (mass_law f) (mass_law g)
  refine ⟨l,r,?_⟩
  rw [uniform_sum (fun a ↦ exception l r (f a)) (fun b ↦ exception l r (g b)),
    exception_mean hl,exception_mean hl]
  linarith

variable [Fintype I] {X : A → I → C} {Y : B → I → C}

theorem budget (hd : Injective (output X Y)) :
    ∃ l r, (Law.uniform (A × B)).mean (fun z ↦ mistakes l r (X z.1) + mistakes l r (Y z.2)) ≤
    31.25 * (Fintype.card I * ceiling - log (Fintype.card (A × B))) := by
  choose l r h using fun i ↦ choose_letters (fun a ↦ X a i) (fun b ↦ Y b i)
  refine ⟨l,r,?_⟩
  simp only [mistakes,← sum_add_distrib,Law.sum_mean]
  refine (sum_le_sum (s := univ) (fun i _ ↦ h i)).trans ?_
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (entropy_log hd) _) (by norm_num)

end TruthMines.Results.ErasureGap
