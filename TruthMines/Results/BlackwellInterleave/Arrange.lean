module

public import TruthMines.Results.BlackwellInterleave.Profile
public import TruthMines.Results.BlackwellCorner.Arrange

/-!
# Coupled rearrangement at fixed counts

The two lists may have different alphabets and lengths. A single
terminal knows the marks in both. Within one pair of counts the product
permutation group acts transitively on the pairs of mark patterns. Thus
the same number of permutation pairs leads to a prescribed joint
template from each possible word.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

namespace Lists

variable {Ω Γ X Y A B I J : Type} {m n : ℕ}

abbrev Words (Ω Γ : Type) (m n : ℕ) := Word Ω m × Word Γ n
abbrev Counts (m n : ℕ) := Fin (m+1) × Fin (n+1)
abbrev Positions (I J Ω Γ : Type) := (I → Ω) × (J → Γ)
abbrev Layout (I J : Type) := (I → Prop) → (J → Prop) → Prop

def counts (F : Ω → Prop) (G : Γ → Prop) (w : Words Ω Γ m n) : Counts m n :=
  (level F w.1,level G w.2)

def layout (F : Ω → Prop) (G : Γ → Prop) (T : Layout I J) (w : Positions I J Ω Γ) :=
  T (F ∘ w.1) (G ∘ w.2)

def view (I J : Type) (x : Ω → X) (a : Γ → A) := Prod.map (atIndices I x) (atIndices J a)

abbrev read (m n : ℕ) (x : Ω → X) (a : Γ → A) := Prod.map (block m x) (block n a)

variable (F : Ω → Prop) (G : Γ → Prop) (T : Layout I J) (k : Counts m n)

private def valid (w : {w // counts F G w = k}) (e : (I ≃ Fin m) × (J ≃ Fin n)) : Prop :=
  T ((F ∘ w.val.1) ∘ e.1) ((G ∘ w.val.2) ∘ e.2)

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem balanced (w v : {w // counts F G w = k}) :
    Fintype.card {e // valid F G T k w e} = Fintype.card {e // valid F G T k v e} := by
  obtain ⟨p,hp⟩ := Rearrange.align (p := F ∘ w.val.1) (q := F ∘ v.val.1) rfl
    (congrArg (fun z ↦ z.1.val) (w.property.trans v.property.symm))
  obtain ⟨q,hq⟩ := Rearrange.align (p := G ∘ w.val.2) (q := G ∘ v.val.2) rfl
    (congrArg (fun z ↦ z.2.val) (w.property.trans v.property.symm))
  let a := (Equiv.refl I).equivCongr p
  let b := (Equiv.refl J).equivCongr q
  apply Fintype.card_congr ((a.prodCongr b).subtypeEquiv _)
  intro e
  change _ ↔ T (((F ∘ v.val.1) ∘ p) ∘ e.1) (((G ∘ v.val.2) ∘ q) ∘ e.2)
  rw [hp,hq]
  rfl

variable (ht : ∀ u v, T u v → weight u = k.1.val ∧ weight v = k.2.val)

include ht in
private def place (e : (I ≃ Fin m) × (J ≃ Fin n)) :
    {w // valid F G T k w e} ≃ Subtype (layout F G T) where
  toFun w := ⟨(w.val.val.1 ∘ e.1,w.val.val.2 ∘ e.2),w.property⟩
  invFun v := ⟨⟨(v.val.1 ∘ e.1.symm,v.val.2 ∘ e.2.symm),by
    obtain ⟨hu,hv⟩ := ht (F ∘ v.val.1) (G ∘ v.val.2) v.property
    apply Prod.ext
    · apply Fin.ext
      exact (weight_comp (F ∘ v.val.1) e.1.symm).trans hu
    · apply Fin.ext
      exact (weight_comp (G ∘ v.val.2) e.2.symm).trans hv⟩,by
    change T (((F ∘ v.val.1) ∘ e.1.symm) ∘ e.1) (((G ∘ v.val.2) ∘ e.2.symm) ∘ e.2)
    simpa [Function.comp_assoc] using (show T (F ∘ v.val.1) (G ∘ v.val.2) from v.property)⟩
  left_inv w := by ext <;> simp
  right_inv v := by ext <;> simp

include ht in
omit [DecidableEq I] [DecidableEq J] in
private theorem same (e : (I ≃ Fin m) × (J ≃ Fin n)) (x : Ω → X) (a : Γ → A) :
    Same (place F G T k ht e)
      (branch (fun w ↦ valid F G T k w e) (piece (counts F G) k (read m n x a)))
      (branch (layout F G T) (view I J x a)) := by
  intro u v
  have he {L K Z : Type} (e : L ≃ K) (l r : K → Z) :
      l = r ↔ l ∘ e = r ∘ e :=
    ⟨fun h ↦ by rw [h],fun h ↦ funext fun i ↦ by simpa using congrFun h (e.symm i)⟩
  simp only [piece,branch,view,read,Function.comp_apply,Prod.map,Prod.mk.injEq]
  exact and_congr (he e.1 (x ∘ u.val.val.1) (x ∘ v.val.val.1))
    (he e.2 (a ∘ u.val.val.2) (a ∘ v.val.val.2))

variable [Fintype Ω] [Fintype Γ] {x : Ω → X} {y : Ω → Y} {a : Γ → A} {b : Γ → B}

include ht in
theorem arrange (hx : Local x F) (ha : Local a G) (hk : Nonempty {w // counts F G w = k})
    (hi : Fintype.card I = m) (hj : Fintype.card J = n) (hp : ∃ u v, T u v) {d : ℝ}
    (h : Nonempty (Subtype (layout F G T)) → Profit (branch (layout F G T) (view I J x a)) (branch (layout F G T) (view I J y b)) d) :
    Profit (piece (counts F G) k (read m n x a)) (piece (counts F G) k (read m n y b)) d := by
  apply Profit.cover (valid F G T k) _ _ (balanced F G T k)
  · intro e he
    exact (h (he.map (place F G T k ht e))).relabel (same F G T k ht e x a) (same F G T k ht e y b)
  · intro u v h₀
    have hu : F ∘ u.val.1 = F ∘ v.val.1 := hx.block_map m _ _ (congrArg Prod.fst h₀)
    have hv : G ∘ u.val.2 = G ∘ v.val.2 := ha.block_map n _ _ (congrArg Prod.snd h₀)
    funext e
    unfold valid
    rw [hu,hv]
  · intro w
    obtain ⟨u,v,huv⟩ := hp
    obtain ⟨e,he⟩ := Rearrange.align (p := u) (q := F ∘ w.val.1)
      (hi.trans (Fintype.card_fin m).symm)
      ((ht _ _ huv).1.trans (congrArg (fun z ↦ z.1.val) w.property.symm))
    obtain ⟨l,hl⟩ := Rearrange.align (p := v) (q := G ∘ w.val.2)
      (hj.trans (Fintype.card_fin n).symm)
      ((ht _ _ huv).2.trans (congrArg (fun z ↦ z.2.val) w.property.symm))
    exact ⟨(e,l),by simp only [valid,he,hl,huv]⟩

end Lists

end TruthMines.BMC.Corner.Interleave
