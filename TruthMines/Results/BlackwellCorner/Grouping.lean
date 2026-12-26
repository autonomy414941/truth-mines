module

public import TruthMines.Results.BlackwellCorner.Arrange

/-!
# Grouping two marks at a time

A template on the finite set of positions I specifies the allowed pairs.
Conditional on the total mark count, the left terminal discloses an
ordering into independent groups with that template and two sorts of
leftovers. The pair within each group stays private.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

namespace Groups

variable {Ω X Y I : Type} {F : Ω → Prop} {T : (I → Prop) → Prop}
  {P : Point} {x : Ω → X} {y : Ω → Y} {t r s : ℝ} {g a b n : ℕ}

private abbrev Places (I : Type) (g a b : ℕ) := (Fin g × I) ⊕ Fin a ⊕ Fin b

private def layout (T : (I → Prop) → Prop) (g a b : ℕ) (u : Places I g a b → Prop) :=
  (∀ i, T (fun j ↦ u (.inl (i,j)))) ∧
  (∀ i, u (.inr (.inl i))) ∧ (∀ i, ¬ u (.inr (.inr i)))

private theorem exists_layout (ht : ∃ v, T v) (g a b : ℕ) : ∃ u, layout T g a b u := by
  obtain ⟨v,hv⟩ := ht
  exact ⟨Sum.elim (fun z ↦ v z.2) (Sum.elim (fun _ ↦ True) (fun _ ↦ False)),fun _ ↦ hv,
    fun _ ↦ trivial,fun _ ↦ id⟩

private theorem fixed_weight [Fintype I] (ht : ∀ v, T v → weight v = 2)
    (u : Places I g a b → Prop) (h : layout T g a b u) : weight u = g * 2 + a := by
  rw [weight_sum,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sum_type]
  have hh (i : Fin g) : ∑ j, (if u (.inl (i,j)) then 1 else (0 : ℕ)) = 2 := by
    simpa only [weight_sum] using ht _ (h.1 i)
  simp [hh,h.2.1,h.2.2]

private def distribute (F : Ω → Prop) (T : (I → Prop) → Prop) (g a b : ℕ) :
    {w // template F (layout T g a b) w} ≃
      Word (Subtype (template F T)) g × Word (Subtype F) a × Word (Subtype (unmarked F)) b where
  toFun w := (fun i ↦ ⟨fun j ↦ w.val (.inl (i,j)),w.property.1 i⟩,
    fun i ↦ ⟨w.val (.inr (.inl i)),w.property.2.1 i⟩,
    fun i ↦ ⟨w.val (.inr (.inr i)),w.property.2.2 i⟩)
  invFun v := ⟨Sum.elim (fun z ↦ (v.1 z.1).val z.2)
    (Sum.elim (fun i ↦ (v.2.1 i).val) (fun i ↦ (v.2.2 i).val)),
    fun i ↦ (v.1 i).property,fun i ↦ (v.2.1 i).property,fun i ↦ (v.2.2 i).property⟩
  left_inv _ := by ext (⟨_,_⟩ | (_|_)) <;> rfl
  right_inv _ := rfl

private theorem identical (F : Ω → Prop) (T : (I → Prop) → Prop) (g a b : ℕ) (x : Ω → X) :
    Same (distribute F T g a b) (branch (template F (layout T g a b)) (atIndices _ x))
      (Prod.map (block g (branch (template F T) (atIndices I x)))
        (Prod.map (block a (branch F x)) (block b (branch (unmarked F) x)))) := by
  intro v w
  simp [branch, block, atIndices, Prod.map, funext_iff, Sum.forall, Prod.forall]
  rfl

variable [Fintype Ω] [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
  [Nonempty (Subtype F)] [Nonempty (Subtype (unmarked F))] [Nonempty (Subtype (template F T))]

private theorem at_groups (h : Joint x y)
    (j : Gain P (branch (template F T) (atIndices I x))
      (branch (template F T) (atIndices I y)) t r s) (g a b : ℕ) :
    Gain P (branch (template F (layout T g a b)) (atIndices _ x))
      (branch (template F (layout T g a b)) (atIndices _ y)) (g*t) (g*r) (g*s) := by
  have : Nonempty (Subtype (template F (layout T g a b))) :=
    Nonempty.map (distribute F T g a b).symm inferInstance
  have ja := (h.restrict F).block_joint a
  have jb := (h.restrict (unmarked F)).block_joint b
  have hh := (j.replicate g).product (finish_direct P (ja.product jb))
  simp only [add_zero] at hh
  exact hh.relabel (identical F T g a b x) (identical F T g a b y)

def groups (d : ℕ) (k : Fin (n+1)) : ℕ := if k.val * d ≤ n then k.val / 2 else 0

theorem at_level (h : Joint x y) (hl : Local x F)
    (ht : ∀ v, T v → weight v = 2)
    (j : Gain P (branch (template F T) (atIndices I x))
      (branch (template F T) (atIndices I y)) t r s)
    (k : Fin (n+1)) (hk : Nonempty {w : Word Ω n // level F w = k}) :
    let g : ℝ := groups (Fintype.card I) k
    Gain P (piece (level F) k (block n x)) (piece (level F) k (block n y))
      (g*t) (g*r) (g*s) := by
  dsimp only [groups]
  split
  next hfit =>
    let g := k.val / 2
    let a := k.val - g*2
    let b := n - (g * Fintype.card I + a)
    have hga : g*2 + a = k.val := by unfold a g; omega
    obtain ⟨w, hw⟩ := Classical.arbitrary (Subtype (template F T))
    have he : ∃ v, T v := ⟨F ∘ w,hw⟩
    have hd : 2 ≤ Fintype.card I := by
      obtain ⟨v,hv⟩ := he
      exact (ht v hv).symm.le.trans (Fintype.card_subtype_le _)
    have hh : g * Fintype.card I + a ≤ n := by
      apply le_trans _ hfit
      rw [← hga,add_mul]
      have h₁ := Nat.mul_le_mul_right (Fintype.card I) (show g ≤ g*2 by omega)
      have h₂ := Nat.mul_le_mul_left a (show 1 ≤ Fintype.card I by omega)
      omega
    have hc : Fintype.card (Places I g a b) = n := by
      simp only [Places,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      rw [← add_assoc, Nat.add_sub_of_le hh]
    have hgroup := at_groups (F := F) (T := T) (P := P) (x := x) (y := y)
      (t := t) (r := r) (s := s) h j g a b
    have hh' := arrange (I := Places I g a b) (P := P) (x := x) (y := y)
      (t := (g:ℝ)*t) (r := (g:ℝ)*r) (s := (g:ℝ)*s) F hl k hk (layout T g a b)
      hc (exists_layout he g a b) (fun z hz ↦ (fixed_weight ht z hz).trans hga)
      (Gain.inst hgroup)
    exact Gain.inst hh'
  next =>
    simp only [Nat.cast_zero,zero_mul]
    exact finish_direct P ((h.block_joint n).on_piece (level F) k)

end Groups

end TruthMines.BMC.Corner
