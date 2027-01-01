module

public import TruthMines.Results.AdderCorner.Bias
public import TruthMines.Results.AdderCorner.Cube

/-!
# Comparing a codebook and the full cube

For functions changing by at most L on one edge, the cost of the
comparison is t times the entropy deficit plus n L²/(8t).
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Finset Function Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {I Ω : Type} {L t : ℝ}

def BoundedChanges (L : ℝ) (f : Word I → ℝ) : Prop :=
  ∀ (i : I) (x y : Word I), (∀ j, j ≠ i → x j = y j) → f x - f y ≤ L

private def smooth (f : Word I → ℝ) (i : I) :=
  fun x ↦ (f (update x i true) + f (update x i false))/2

private theorem update_restrict (s : Finset I) (i : I) (x : Word I) :
    update (restrict s x) i (x i) = restrict (insert i s) x := by
  funext j
  by_cases hj : j = i <;> simp [hj,restrict]

private theorem smooth_bound {f : Word I → ℝ} (hf : BoundedChanges L f) (i : I) :
    BoundedChanges L (smooth f i) := by
  intro j x y h
  have hh (z : Bool) : f (update x i z) - f (update y i z) ≤ L := by
    apply hf j
    intro k hk
    by_cases he : k = i <;> simp [he,h k hk]
  unfold smooth
  linarith only [hh true,hh false]

variable [Fintype I] [Fintype Ω]

private theorem smooth_mean (f : Word I → ℝ) (s : Finset I) (i : I) :
    (fair I).mean (smooth f i ∘ restrict s) = (fair I).mean (f ∘ restrict (insert i s)) := by
  have he (x : Word I) (z : Bool) :
      restrict (insert i s) (update x i z) = update (restrict s x) i z := by
    funext j
    by_cases hj : j = i <;> simp [restrict,hj]
  have hh := fair_pair i (f ∘ restrict (insert i s))
  simp only [comp_apply,he] at hh
  simp only [smooth,comp_def,div_eq_mul_inv,Law.rmul,Law.add]
  simp only [comp_def] at hh
  linarith only [hh]

private theorem transfer_partial (p : Law Ω) (X : Ω → Word I) (ht : 0 < t)
    (s : Finset I) (f : Word I → ℝ) (hf : BoundedChanges L f) :
    p.mean (fun a ↦ f (restrict s (X a))) + t * p.info (restrict s ∘ X) ≤
      (fair I).mean (f ∘ restrict s) + s.card * (t * log 2 + L^2/(8*t)) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he : restrict (∅ : Finset I) = fun _ _ ↦ false := by funext x i; simp [restrict]
    simp [he,comp_def]
  | @insert i s hi ih =>
    have h := ih _ (smooth_bound hf i)
    rw [smooth_mean] at h
    have hc := conditional_bias p (fun a ↦ X a i) ht (restrict s ∘ X)
      (fun x z ↦ f (update x i z)) (L := L) (by
        intro x z w
        apply hf i
        intro j hj
        simp [hj])
    simp only [comp_apply,update_restrict] at hc
    rw [restrict_grow,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    unfold smooth at h
    linarith only [h,hc]

/-- Transfer a uniform mean to an arbitrary injective code. -/
theorem transfer [Nonempty Ω] (X : Ω → Word I) (hX : Injective X) (ht : 0 < t)
    {f : Word I → ℝ} (hf : BoundedChanges L f) :
    (fair I).mean f ≤ (Law.uniform Ω).mean (fun a ↦ f (X a)) +
      t * (Fintype.card I * log 2 - log (Fintype.card Ω)) + Fintype.card I * L^2/(8*t) := by
  have hn : BoundedChanges L (fun x ↦ -f x) := by
    intro i x y h
    simpa only [neg_sub_neg] using hf i y x (fun j hj ↦ (h j hj).symm)
  have he : restrict (univ : Finset I) = id := funext restrict_univ
  have hh := transfer_partial (Law.uniform Ω) X ht univ _ hn
  simp only [he,id_comp,comp_id,id_eq,Law.neg,Law.info_injective _ _ hX,Law.entropy_uniform,
    card_univ] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

end TruthMines.AdderCorner
