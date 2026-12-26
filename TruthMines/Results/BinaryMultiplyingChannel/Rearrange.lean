module

public import TruthMines.Results.BinaryMultiplyingChannel.Cover

/-!
# Rearrangement at a fixed Hamming weight

After revealing the number of marked coordinates, one may arrange the
coordinates in any template supported on that weight. Every word belongs
to the same number of permuted copies of the template. The regular cover
lemma thus applies without revealing the marked positions within a group.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {I J Ω X Y : Type} {n : ℕ}

def weight [Fintype I] (p : I → Prop) : ℕ := Fintype.card (Subtype p)

theorem weight_comp [Fintype I] [Fintype J] (p : I → Prop) (e : J ≃ I) :
    weight (p ∘ e) = weight p :=
  Fintype.card_congr (e.subtypeEquiv (fun _ ↦ Iff.rfl))

theorem Rearrange.align [Fintype I] [Fintype J]
    {p : I → Prop} {q : J → Prop} (hc : Fintype.card I = Fintype.card J)
    (h : weight p = weight q) : ∃ e : I ≃ J, q ∘ e = p := by
  let a := Fintype.equivOfCardEq (show Fintype.card (Subtype p) = Fintype.card (Subtype q) from h)
  let b := Fintype.equivOfCardEq (show Fintype.card {i // ¬p i} = Fintype.card {j // ¬q j}
    by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc]; unfold weight at h; rw [h])
  refine ⟨(Equiv.sumCompl p).symm.trans ((a.sumCongr b).trans (Equiv.sumCompl q)), ?_⟩
  funext i
  by_cases hi : p i
  · simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,
      Equiv.sumCongr_apply, Sum.map_inl]
    exact propext (iff_of_true (a ⟨i, hi⟩).property hi)
  · simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi,
      Equiv.sumCongr_apply, Sum.map_inr]
    exact propext (iff_of_false (b ⟨i, hi⟩).property hi)

def level (F : Ω → Prop) (w : Word Ω n) : Fin (n + 1) :=
  ⟨weight (F ∘ w), Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

def atIndices (I : Type) (x : Ω → X) (w : I → Ω) : I → X := x ∘ w

def template (F : Ω → Prop) (T : (I → Prop) → Prop) (w : I → Ω) : Prop := T (F ∘ w)

namespace Rearrange

variable (F : Ω → Prop) (T : (I → Prop) → Prop) (k : Fin (n + 1))

def valid (w : {w : Word Ω n // level F w = k}) (e : I ≃ Fin n) : Prop :=
  T ((F ∘ w.val) ∘ e)

theorem balanced [Fintype I] [DecidableEq I] (w v : {w : Word Ω n // level F w = k}) :
    Fintype.card {e // valid F T k w e} = Fintype.card {e // valid F T k v e} := by
  obtain ⟨p, hp⟩ := align (p := F ∘ w.val) (q := F ∘ v.val) rfl
    (by exact congrArg Fin.val (w.property.trans v.property.symm))
  apply Fintype.card_congr (((Equiv.refl I).equivCongr p).subtypeEquiv _)
  intro e
  change T ((F ∘ w.val) ∘ e) ↔ T (((F ∘ v.val) ∘ p) ∘ e)
  rw [hp]

variable [Fintype I] (ht : ∀ b, T b → weight b = k.val)

include ht in
def rearrange (e : I ≃ Fin n) :
    {w // valid F T k w e} ≃ {w // template F T w} where
  toFun w := ⟨w.val.val ∘ e, w.property⟩
  invFun v := ⟨⟨v.val ∘ e.symm, by
    apply Fin.ext
    change weight ((F ∘ v.val) ∘ e.symm) = _
    rw [weight_comp]
    exact ht _ v.property⟩, by
    change T (((F ∘ v.val) ∘ e.symm) ∘ e)
    simpa [Function.comp_assoc] using (show T (F ∘ v.val) from v.property)⟩
  left_inv w := by ext i; simp
  right_inv v := by ext i; simp

include ht in
theorem same (e : I ≃ Fin n) (x : Ω → X) :
    Same (rearrange F T k ht e)
      (branch (fun w ↦ valid F T k w e) (piece (level F) k (block n x)))
      (branch (template F T) (atIndices I x)) := by
  intro u v
  change (x ∘ u.val.val) = (x ∘ v.val.val) ↔
    (x ∘ u.val.val) ∘ e = (x ∘ v.val.val) ∘ e
  exact ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦
    by simpa using congrFun h (e.symm i)⟩

end Rearrange

open Rearrange

theorem Joint.arrange [Fintype Ω] [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
    {x : Ω → X} {y : Ω → Y} (h : Joint x y) (F : Ω → Prop) (hl : Local x F)
    (k : Fin (n + 1)) (hk : Nonempty {w : Word Ω n // level F w = k})
    (T : (I → Prop) → Prop) (hc : Fintype.card I = n) (hpos : ∃ b, T b)
    (ht : ∀ b, T b → weight b = k.val)
    {r : ℝ} (hr : r ≤ credit (branch (template F T) (atIndices I x))
      (branch (template F T) (atIndices I y))) :
    Earn (piece (level F) k (block n x)) (piece (level F) k (block n y)) r := by
  apply ((h.block_joint n).on_piece (level F) k).cover (valid F T k) _ _
    (balanced F T k) r _
  · intro w v hw
    have he : F ∘ w.val = F ∘ v.val := hl.block_map n _ _ hw
    funext e
    unfold valid
    rw [he]
  · intro w
    obtain ⟨b, hb⟩ := hpos
    obtain ⟨e, he⟩ := align (p := b) (q := F ∘ w.val) (hc.trans (Fintype.card_fin n).symm)
      ((ht _ hb).trans (congrArg Fin.val w.property.symm))
    exact ⟨e, by rw [valid, he]; exact hb⟩
  · intro e he
    rw [credit_congr (rearrange F T k ht e) (same F T k ht e x) (same F T k ht e y)]
    exact hr

end TruthMines.BMC
