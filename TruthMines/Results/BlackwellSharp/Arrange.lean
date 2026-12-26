module

public import TruthMines.Results.BlackwellSharp.Slots

/-!
# Turning the pooling strategy into extra queries

Use the two-mark grouping theorem with two disjoint sets of slots
and exactly one mark in each. For sufficiently rare silences the
fixed slot alphabet fits. Each mark gives the prescribed yield.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Finset Filter Real
open scoped Classical

open Pairs Shares
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

namespace Slots

variable {A U D T : Type} {P : Point} {Z : Ticket} {β : ℝ} {k : ℕ}

def template2 (p : D ⊕ D → Prop) := unique (p ∘ Sum.inl) ∧ unique (p ∘ Sum.inr)

theorem weight_two [Fintype D] (p : D ⊕ D → Prop) (h : template2 p) :
    weight p = 2 := by
  have h₁ := unique_weight _ h.1
  have h₂ := unique_weight _ h.2
  rw [weight_sum] at h₁ h₂
  rw [weight_sum,Fintype.sum_sum_type]
  exact congrArg₂ (·+·) h₁ h₂

def separate (A U D : Type) :
    {w : D ⊕ D → Residual A U // template marked template2 w} ≃
      Single A U D × Single A U D where
  toFun w := (⟨w.val ∘ Sum.inl,w.property.1⟩,⟨w.val ∘ Sum.inr,w.property.2⟩)
  invFun v := ⟨Sum.elim v.1.val v.2.val,v.1.property,v.2.property⟩
  left_inv _ := by ext (a|a) <;> rfl
  right_inv _ := rfl

theorem separate_same {X : Type} (x : Residual A U → X) :
    Same (separate A U D) (branch (template marked template2) (atIndices _ x))
      (Prod.map (branch (template marked unique) (atIndices D x))
        (branch (template marked unique) (atIndices D x))) := by
  intro v w
  simp [separate,branch,atIndices,Prod.map,funext_iff,Sum.forall]
  rfl

theorem combine [AddCommGroup D] [Fintype D] [DecidableEq D] [Fintype A] [Fintype U]
    [Nonempty A] [Nonempty U] (hb : 0 ≤ β)
    (h : Use Z P (Prod.fst : D × Bool → _) observe β)
    (hf : 2 * mass D * (2 * mass A / (2 * mass A + mass U)) < 1) :
    Use Z P (Pairs.first (A := A) (U := U)) Pairs.second
      (2 * mass A / (2 * mass A + mass U) * β) := by
  have hm : Nonempty (Subtype (marked (A := A) (U := U))) :=
    ⟨⟨.inl (Classical.arbitrary A,false),rfl⟩⟩
  have hu : Nonempty (Subtype (unmarked (marked (A := A) (U := U)))) :=
    ⟨⟨.inr (Classical.arbitrary U),Bool.false_ne_true⟩⟩
  have hn := Nonempty.map (placeEquiv (A := A) (U := U) (D := D)) inferInstance
  have hd := Nonempty.map (separate A U D).symm inferInstance
  have hg := use_single (A := A) (U := U) h
  have hj := (hg.product hg).relabel (separate_same Pairs.first) (separate_same Pairs.second)
  have hs : (Fintype.card (D ⊕ D) : ℝ) * portion (marked (A := A) (U := U)) < 1 := by
    rw [mark_fraction,show (Fintype.card (D ⊕ D) : ℝ) = 2*mass D by simp [mass,two_mul]]
    exact hf
  have hp := add_nonneg hb hb
  have hh := Groups.pair_rate residual_joint local_mark weight_two hs
    hp (mul_nonneg hp Z.hf) (mul_nonneg hp Z.hr) hj
  rw [mark_fraction] at hh
  unfold Use
  convert hh using 1 <;> ring

def divide (T : Type) (k : ℕ) : Word (Label T k × Bool) k ≃ Draw T k :=
  Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ Label T k) (fun _ ↦ Bool)

theorem divide_right [AddCommGroup T] : Same (divide T k) (block k observe) Shares.read := by
  intro w v
  constructor
  · intro h
    refine Prod.ext (funext fun i ↦ (Prod.mk.inj (congrFun h i)).1) (funext fun i ↦ ?_)
    have he := (Prod.mk.inj (congrFun h i)).2
    simpa [Shares.read,visible,ones,divide,block,observe] using he
  · intro h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    funext i
    apply Prod.ext (congrFun h₁ i)
    simpa [Shares.read,visible,ones,divide,block,observe] using congrFun h₂ i

theorem from_draw [AddCommGroup T] [Fintype T] (hk : 0 < k)
    (h : Use Z P (Prod.fst : Draw T k → _) Shares.read (k*β)) :
    Use Z P (Prod.fst : Label T k × Bool → _) observe β := by
  have hh := h.relabel (x := block k Prod.fst) (fun _ _ ↦ Iff.rfl) divide_right
  have he := hh.unblock hk
  rw [mul_div_cancel_left₀ _ (by positivity)] at he
  exact he

end Slots

end TruthMines.BMC.Corner.Sharp
