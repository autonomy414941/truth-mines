module

public import TruthMines.Results.AdderRate.Marking

/-!
# Code pairs on the unmarked coordinates
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

open IntegerAdder TruthMines.Core.InformationTheory.ExponentialPacking

variable {I A B : Type} (X : A → I → Letter 0) (Y : B → I → Letter 0)
  (m : I → Mark)

abbrev Free := {i : I // m i = none}
abbrev Left := {a : A // ∀ i o, m i = some o → X a i = bit o}
abbrev Right := {a : B // ∀ i o, m i = some o → Y a i = bit (!o)}

def restrictX (a : Left X m) (i : Free m) := X a.val i.val
def restrictY (a : Right Y m) (i : Free m) := Y a.val i.val

def embed (u : Left X m × Right Y m) : A × B := (u.1.val,u.2.val)

theorem embed_inj : Injective (embed X Y m) := by
  intro u v e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

theorem restrict_decodes (hd : Decodes X Y) : Decodes (restrictX X m) (restrictY Y m) := by
  intro a b a' b' h
  suffices a.val = a'.val ∧ b.val = b'.val from
    ⟨Subtype.ext this.1,Subtype.ext this.2⟩
  apply hd
  intro i
  cases e : m i with
  | none => exact h ⟨i,e⟩
  | some o => rw [a.property i o e,b.property i o e,a'.property i o e,b'.property i o e]

variable [Fintype I]

private theorem mask_embed (β : ℝ) (u : Left X m × Right Y m) :
    mask X Y β m (embed X Y m u) = ∏ i, scale β (m i) := by
  refine prod_congr rfl fun i _ ↦ ?_
  cases e : m i with
  | none => rfl
  | some o => simp only [embed, tag, u.1.property i o e, u.2.property i o e,
      and_self, ite_true, scale, markScale]

private theorem of_mask_ne {β : ℝ} {z : A × B} (h : mask X Y β m z ≠ 0) :
    ∃ u, embed X Y m u = z := by
  have he (i : I) (o : Bool) (e : m i = some o) :
      X z.1 i = bit o ∧ Y z.2 i = bit (!o) := by
    by_contra hn
    exact h (prod_eq_zero (mem_univ i) (by rw [e, tag, ite_eq_right hn]))
  exact ⟨(⟨z.1,fun i o e ↦ (he i o e).1⟩,⟨z.2,fun i o e ↦ (he i o e).2⟩),rfl⟩

theorem transport [Fintype A] [Fintype B] (b : I → ℝ) (β w : ℝ) (H : A × B → ℝ) :
    ∑ z, joint X Y b β w m z * H z =
      (∏ i, scale β (m i)) * ∑ u, weight X Y b w (embed X Y m u) * H (embed X Y m u) := by
  rw [← sum_subset (subset_univ (univ.image (embed X Y m))) (by
    intro z _ hz
    have e : mask X Y β m z = 0 := by
      by_contra h
      obtain ⟨u, rfl⟩ := of_mask_ne X Y m h
      exact hz (mem_image_of_mem _ (mem_univ _))
    simp [joint, e]), sum_image (embed_inj X Y m).injOn, mul_sum]
  exact sum_congr rfl fun u _ ↦ by rw [joint, mask_embed, mul_assoc]

def imposed (b : I → ℝ) := ∑ i, forced (b i) (m i)

theorem fields_embed (b : I → ℝ) (u : Left X m × Right Y m) :
    fields X Y b (embed X Y m u) =
      fields (restrictX X m) (restrictY Y m) (fun i ↦ b i.val) u + imposed m b := by
  let g (i : I) := field (b i) (X u.1.val i) (Y u.2.val i)
  have he : ∑ i : Free m, forced (b i.val) (m i.val) = 0 :=
    sum_eq_zero fun i _ ↦ by rw [i.property,forced]
  change ∑ i, g i = (∑ i : Free m, g i.val) + ∑ i, forced (b i) (m i)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ m i = none) g,
    ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ m i = none) (fun i ↦ forced (b i) (m i)),
    he, zero_add]
  congr 1
  apply sum_congr rfl
  rintro ⟨i,hi⟩ _
  cases e : m i with
  | none => exact False.elim (hi e)
  | some o => simp only [g, u.1.property i o e, u.2.property i o e, forced]

theorem centers_embed (u : Left X m × Right Y m) :
    centers X Y (embed X Y m u) =
      centers (restrictX X m) (restrictY Y m) u + markCount m := by
  let g (i : I) := center (addLetter (X u.1.val i) (Y u.2.val i))
  have he : ∑ i : Free m, marked (m i.val) = 0 :=
    sum_eq_zero fun i _ ↦ by rw [i.property,marked]
  change ∑ i, g i = (∑ i : Free m, g i.val) + ∑ i, marked (m i)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ m i = none) g,
    ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ m i = none) (fun i ↦ marked (m i)),
    he, zero_add]
  congr 1
  apply sum_congr rfl
  rintro ⟨i,hi⟩ _
  cases e : m i with
  | none => exact False.elim (hi e)
  | some o =>
    simp only [g, u.1.property i o e, u.2.property i o e, marked]
    cases o <;> norm_num [center,point,bit,mid,addLetter,Fin.ext_iff]


/-- The budget factors into an unmarked product and a constant from all fixed letters. -/
theorem budget_split (b : I → ℝ) (base C r ν β : ℝ) :
    ∏ i, budget base C r ν β (b i) (m i) =
      (∏ i, scale β (m i)) * (exp (r*imposed m b - ν*markCount m) *
        ∏ i : Free m, exp (base+(r^2/C-r)*(b i.val)^2)) := by
  let g (i : I) := if m i = none then exp (base+(r^2/C-r)*(b i)^2) else 1
  have he : (∏ i : Free m, exp (base+(r^2/C-r)*(b i.val)^2)) = ∏ i, g i := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i ↦ m i = none) g,
      prod_eq_one (f := fun i : {i // ¬ m i = none} ↦ g i.val)
        (fun i _ ↦ by simp [g,i.property]), mul_one]
    exact prod_congr rfl fun i _ ↦ by simp [g,i.property]
  rw [he,imposed,markCount,mul_sum,mul_sum,← sum_sub_distrib,exp_sum,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  cases e : m i <;> simp [budget, scale, markScale, forced, marked, g, e]

end TruthMines.Results.AdderRate
