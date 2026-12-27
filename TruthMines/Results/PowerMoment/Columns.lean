module

public import TruthMines.Results.PowerMoment.Free

/-! # Grouping independent coordinates into equal blocks -/

@[expose] public section

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.SurfaceSieve Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace PowerMoment

abbrev Idx (β : Type) (m d : ℕ) := β ⊕ Fin m × Fin d

variable {β E : Type} [Field E] [CharZero E] {m d : ℕ}

def fstCoord (k : Fin d) : J := ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩

def columns (d : ℕ) (b : β → E) (x : Fin m → J → E) : Idx β m d → E :=
  Sum.elim b fun t => x t.1 (fstCoord t.2)

lemma Free.left {b : β → E} {x : Fin m → J → E} (h : Free (columns d b x)) :
    Free b := h.comp Sum.inl Sum.inl_injective

lemma Free.empty {b : β → E} (hb : Free b) (d : ℕ) (x : Fin 0 → J → E) :
    Free (columns d b x) := by
  let f : Idx β 0 d → β := Sum.elim id fun v => Fin.elim0 v.1
  have hf : Function.LeftInverse Sum.inl f := by
    rintro (i|⟨j,k⟩)
    · rfl
    · exact Fin.elim0 j
  have hh : columns d b x = b ∘ f := by
    funext j
    rcases j with i|⟨j,k⟩
    · rfl
    · exact Fin.elim0 j
  rw [hh]
  exact hb.comp f hf.injective

lemma Free.cons {b : β → E} {x : Fin m → J → E} {y : J → E}
    (h : Free (Sum.elim (columns d b x) (y ∘ (fstCoord (d:=d))))) :
    Free (columns d b (Fin.cons y x)) := by
  let f : Idx β (m+1) d → Idx β m d ⊕ Fin d :=
    Sum.elim (Sum.inl ∘ Sum.inl) fun p =>
      Fin.cases (Sum.inr p.2) (fun i => Sum.inl (.inr (i,p.2))) p.1
  let g : Idx β m d ⊕ Fin d → Idx β (m+1) d :=
    Sum.elim (Sum.elim Sum.inl fun p => Sum.inr (p.1.succ,p.2)) fun k => Sum.inr (0,k)
  have hg : Function.LeftInverse g f := by
    rintro (i|⟨j,k⟩)
    · rfl
    cases j using Fin.cases <;> simp [g,f]
  have hf : columns d b (Fin.cons y x) =
      Sum.elim (columns d b x) (y ∘ fstCoord) ∘ f := by
    funext i
    rcases i with i|⟨j,k⟩
    · rfl
    cases j using Fin.cases <;> simp [f,columns]
  rw [hf]
  exact h.comp f hg.injective

lemma Free.add_one {b : β → E} {y : J → E} (h : Free (extend b (y 0))) :
    Free (Sum.elim b (y ∘ (fstCoord (d:=1)))) := by
  let f : β ⊕ Fin 1 → Option β := Sum.elim some (fun _ => none)
  have hh : Function.LeftInverse (Option.elim · (.inr 0) Sum.inl) f := by
    rintro (i|k)
    · rfl
    fin_cases k
    rfl
  have he : Sum.elim b (y ∘ fstCoord) = extend b (y 0) ∘ f := by
    funext i
    rcases i with i|k
    · rfl
    fin_cases k
    rfl
  rw [he]
  exact h.comp f hh.injective

lemma Free.add_two {b : β → E} {y : J → E} (h : Free (extend (extend b (y 0)) (y 1))) :
    Free (Sum.elim b (y ∘ (fstCoord (d:=2)))) := by
  let f : β ⊕ Fin 2 → Option (Option β) :=
    Sum.elim (some ∘ some) fun i => if i = 0 then some none else none
  let g : Option (Option β) → β ⊕ Fin 2 :=
    fun i => i.elim (.inr 1) fun k => k.elim (.inr 0) Sum.inl
  have hh : Function.LeftInverse g f := by
    rintro (i|k)
    · rfl
    fin_cases k <;> rfl
  have he : Sum.elim b (y ∘ fstCoord) = extend (extend b (y 0)) (y 1) ∘ f := by
    funext i
    rcases i with i|k
    · rfl
    fin_cases k <;> rfl
  rw [he]
  exact h.comp f hh.injective

end PowerMoment
