module

public import TruthMines.Results.BlackwellInterleave.Payoff

/-!
# Removing auxiliary tags on one profile

Every location pattern of the prescribed weight has the same number
of compatible tag words. The right view determines that pattern. A
private label can therefore supply the tags without transmitting them.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

namespace Tags

variable {n : ℕ} {h : Fin (n+1)}

abbrev Plain (h : Fin (n+1)) := {w : Word Match n // level inside w = h}
abbrev Marked (h : Fin (n+1)) := {w : Word Trio n // level paired w = h}

abbrev Shape (h : Fin (n+1)) := {u : Fin n → Prop // weight u = h.val}
private def shape (w : Plain h) : Shape h := ⟨inside ∘ w.val,congrArg Fin.val w.property⟩
def pos (t : Tag) : Prop := t.isRight

abbrev TagsOf (u : Shape h) := {w : Word Tag n // pos ∘ w = u.val}

private def remove (v : Marked h) : Plain h := ⟨strip ∘ v.val,v.property⟩
private def labels (v : Marked h) : TagsOf (shape (remove v)) := ⟨Prod.fst ∘ v.val,rfl⟩

private theorem matching (u v : Shape h) : Fintype.card (TagsOf u) = Fintype.card (TagsOf v) := by
  obtain ⟨e,he⟩ := Rearrange.align (p := v.val) (q := u.val) rfl
    (v.property.trans u.property.symm)
  apply Fintype.card_congr
  exact {
    toFun := fun w ↦ ⟨w.val ∘ e,by change (pos ∘ w.val) ∘ e = v.val; rw [w.property,he]⟩
    invFun := fun z ↦ ⟨z.val ∘ e.symm,by
      change (pos ∘ z.val) ∘ e.symm = u.val
      rw [z.property,← he]
      simp [Function.comp_assoc]⟩
    left_inv := fun w ↦ by ext i; simp
    right_inv := fun z ↦ by ext i; simp }

variable {K : Type} (e : ∀ u : Shape h, K ≃ TagsOf u)

private def augment (w : Plain h × K) : Marked h :=
  ⟨fun i ↦ ((e (shape w.1) w.2).val i,(w.1.val i).2),by
    apply Fin.ext
    change weight (pos ∘ (e (shape w.1) w.2).val) = h.val
    rw [(e (shape w.1) w.2).property,(shape w.1).property]⟩

private theorem recover (w : Plain h × K) : remove (augment e w) = w.1 := by
  apply Subtype.ext
  funext i
  apply Prod.ext
  · have hh := congrFun (e (shape w.1) w.2).property i
    exact Bool.eq_iff_iff.mpr (Iff.of_eq hh)
  · rfl

private theorem augment_inj : Function.Injective (augment e) := by
  rintro ⟨w,k⟩ ⟨v,l⟩ he
  have hh : w = v := (recover e (w,k)).symm.trans ((congrArg remove he).trans (recover e (v,l)))
  subst v
  refine Prod.ext rfl ?_
  apply (e (shape w)).injective
  exact Subtype.ext (congrArg (fun z : Marked h ↦ Prod.fst ∘ z.val) he)

private def equiv : Plain h × K ≃ Marked h :=
  Equiv.ofBijective (augment e) ⟨augment_inj e,by
    intro v
    refine ⟨(remove v,(e _).symm (labels v)),?_⟩
    apply Subtype.ext
    funext i
    change ((e _ ((e _).symm (labels v))).val i,(v.val i).2) = _
    rw [Equiv.apply_symm_apply]
    rfl⟩

private theorem left (w : Plain h × K) :
    piece (level paired) h (block n tx) (equiv e w) =
      piece (level inside) h (block n cx) w.1 :=
  congrArg (piece (level inside) h (block n cx)) (recover e w)

private theorem right (w z : Plain h × K) :
    piece (level paired) h (block n ty) (equiv e w) =
      piece (level paired) h (block n ty) (equiv e z) ↔
    mark K (piece (level inside) h (block n cy)) w =
      mark K (piece (level inside) h (block n cy)) z := by
  let f := piece (level inside) h (block n cy)
  have he (v : Plain h × K) : piece (level paired) h (block n ty) (equiv e v) =
      fun i ↦ ((e (shape v.1) v.2).val i,f v.1 i) := by
    funext i
    exact Prod.ext rfl (congrFun (congrArg f (recover e v)) i)
  have hf : f w.1 = f z.1 → shape w.1 = shape z.1 :=
    fun hw ↦ Subtype.ext (local_inside.block_map n _ _ hw)
  rw [he,he]
  change _ ↔ (f w.1,w.2) = (f z.1,z.2)
  rw [Prod.mk.injEq]
  constructor
  · intro hm
    have hg : f w.1 = f z.1 := funext fun i ↦ congrArg Prod.snd (congrFun hm i)
    refine ⟨hg,?_⟩
    rw [hf hg] at hm
    exact (e _).injective (Subtype.ext (funext fun i ↦ congrArg Prod.fst (congrFun hm i)))
  · rintro ⟨hg,hk⟩
    rw [hf hg,hg,hk]

theorem untag {d : ℝ} (hn : Nonempty (Marked h))
    (p : Profit (piece (level paired) h (block n tx)) (piece (level paired) h (block n ty)) d) :
    Profit (piece (level inside) h (block n cx)) (piece (level inside) h (block n cy)) d := by
  let w := Classical.arbitrary (Marked h)
  let L := TagsOf (shape (remove w))
  let a (u : Shape h) : L ≃ TagsOf u := Fintype.equivOfCardEq (matching _ _)
  have : Nonempty L := ⟨labels w⟩
  have : Nonempty (Plain h) := ⟨remove w⟩
  apply Profit.flip
  apply Profit.unmark (Γ := L)
  apply p.flip.relabel (m := equiv a)
  · intro u v; exact (right a u v).symm
  · intro u v; rw [left,left]; rfl

theorem plain_nonempty (hn : Nonempty (Marked h)) : Nonempty (Plain h) := hn.map remove

end Tags

end TruthMines.BMC.Corner.Interleave
