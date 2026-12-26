module

public import TruthMines.Results.BlackwellInterleave.Arrange

/-!
# Using only part of each list

Enlarge the two index sets with surplus positions of prescribed mark
counts. The restriction placed on these positions is independent of
the desired template. They may be exchanged directly.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical

namespace Lists

variable {Ω Γ X Y A B I J : Type} {m n r s : ℕ}

def Fits (I : Type) [Fintype I] (r : ℕ) (i : Fin (m+1)) :=
  Fintype.card I ≤ m ∧ r ≤ i.val ∧ Fintype.card I + i.val ≤ r + m

private theorem fixed {l a : ℕ} (h : a ≤ l) : ∃ u : Fin l → Prop, weight u = a := by
  let e : {i : Fin l // i.val < a} ≃ Fin a :=
    ⟨fun i ↦ ⟨i.val.val,i.property⟩,fun i ↦ ⟨⟨i.val,i.isLt.trans_le h⟩,i.isLt⟩,
      fun _ ↦ rfl,fun _ ↦ rfl⟩
  have hc {p : Fin l → Prop} (d : Subtype p ≃ Fin a) : weight p = a :=
    (Fintype.card_congr d).trans (Fintype.card_fin a)
  exact ⟨_,hc e⟩

private def extra (l t u v : ℕ) : Layout (Fin l) (Fin t) :=
  fun p q ↦ weight p = u ∧ weight q = v

private def pad {I' J' : Type} (T : Layout I J) (E : Layout I' J') : Layout (I ⊕ I') (J ⊕ J') :=
  fun p q ↦ T (p ∘ Sum.inl) (q ∘ Sum.inl) ∧ E (p ∘ Sum.inr) (q ∘ Sum.inr)

private theorem add_weight {I' : Type} [Fintype I] [Fintype I'] (p : I ⊕ I' → Prop) :
    weight p = weight (p ∘ Sum.inl) + weight (p ∘ Sum.inr) := by
  simp only [weight_sum,Fintype.sum_sum_type,Function.comp_apply]

private def divide {I' J' : Type} (F : Ω → Prop) (G : Γ → Prop)
    (T : Layout I J) (E : Layout I' J') :
    Subtype (layout F G (pad T E)) ≃ Subtype (layout F G T) × Subtype (layout F G E) where
  toFun w := (⟨(w.val.1 ∘ Sum.inl,w.val.2 ∘ Sum.inl),w.property.1⟩,
    ⟨(w.val.1 ∘ Sum.inr,w.val.2 ∘ Sum.inr),w.property.2⟩)
  invFun v := ⟨(Sum.elim v.1.val.1 v.2.val.1,Sum.elim v.1.val.2 v.2.val.2),
    v.1.property,v.2.property⟩
  left_inv w := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> cases i <;> rfl
  right_inv _ := rfl

private theorem same_divide {I' J' : Type} (F : Ω → Prop) (G : Γ → Prop)
    (T : Layout I J) (E : Layout I' J') (x : Ω → X) (a : Γ → A) :
    Same (divide F G T E) (branch (layout F G (pad T E)) (view _ _ x a))
      (Prod.map (branch (layout F G T) (view I J x a)) (branch (layout F G E) (view I' J' x a))) := by
  intro w z
  simp [branch,view,atIndices,Prod.map,funext_iff,Sum.forall,divide]
  tauto

variable [Fintype Ω] [Fintype Γ] [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {x : Ω → X} {y : Ω → Y} {a : Γ → A} {b : Γ → B} {d : ℝ}

private theorem use_extra (F : Ω → Prop) (G : Γ → Prop) (T : Layout I J)
    (E : Layout (Fin m) (Fin n)) (hn : Nonempty (Subtype (layout F G (pad T E))))
    (hxy : Joint x y) (hab : Joint a b)
    (h : Profit (branch (layout F G T) (view I J x a)) (branch (layout F G T) (view I J y b)) d) :
    Profit (branch (layout F G (pad T E)) (view _ _ x a))
      (branch (layout F G (pad T E)) (view _ _ y b)) d := by
  have : Nonempty (Subtype (layout F G T)) := hn.map (Prod.fst ∘ divide F G T E)
  have : Nonempty (Subtype (layout F G E)) := hn.map (Prod.snd ∘ divide F G T E)
  have hh := ((hxy.block_joint m).product (hab.block_joint n)).restrict (layout F G E)
  exact ((h.product (Profit.zero hh)).relabel (same_divide F G T E x a)
      (same_divide F G T E y b)).mono (by simp)

theorem supply (F : Ω → Prop) (G : Γ → Prop) (T : Layout I J)
    (hxy : Joint x y) (hab : Joint a b) (hx : Local x F) (ha : Local a G)
    (ht : ∀ u v, T u v → weight u = r ∧ weight v = s) (hp : ∃ u v, T u v)
    (h : Profit (branch (layout F G T) (view I J x a)) (branch (layout F G T) (view I J y b)) d)
    (k : Counts m n) (hk : Nonempty {w // counts F G w = k})
    (hi : Fits I r k.1) (hj : Fits J s k.2) :
    Profit (piece (counts F G) k (read m n x a)) (piece (counts F G) k (read m n y b)) d := by
  unfold Fits at hi hj
  let l := m - Fintype.card I
  let t := n - Fintype.card J
  let E := extra l t (k.1.val - r) (k.2.val - s)
  apply arrange F G (pad T E) k _ hx ha hk _ _ _
  · intro hn
    exact use_extra F G T E hn hxy hab h
  · intro u v huv
    obtain ⟨hr,hs⟩ := ht _ _ huv.1
    have hu : weight (u ∘ Sum.inr) = k.1.val - r := huv.2.1
    have hv : weight (v ∘ Sum.inr) = k.2.val - s := huv.2.2
    rw [add_weight,add_weight,hr,hs,hu,hv]
    omega
  · rw [Fintype.card_sum,Fintype.card_fin]; unfold l; omega
  · rw [Fintype.card_sum,Fintype.card_fin]; unfold t; omega
  · obtain ⟨u,v,huv⟩ := hp
    obtain ⟨p,hp⟩ := fixed (show k.1.val - r ≤ l by unfold l; omega)
    obtain ⟨q,hq⟩ := fixed (show k.2.val - s ≤ t by unfold t; omega)
    exact ⟨Sum.elim u p,Sum.elim v q,huv,hp,hq⟩

end Lists

end TruthMines.BMC.Corner.Interleave
