module

public import TruthMines.Results.BlackwellInterleave.Robust

/-!
# Protocols on a factor

A plan may precede any robust continuation on a second factor. The
restriction is allowed to correlate the factors arbitrarily. This makes
the construction composable at every node of a finite decision tree.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical

variable {Ω Γ X Y A B J : Type} [Fintype Ω] [Fintype Γ]
  {x : Ω → X} {y : Ω → Y} {a : Γ → A} {b : Γ → B} {f : Ω → J}
  {c : Ω → ℝ} {d : Γ → ℝ}

def Plan (x : Ω → X) (y : Ω → Y) (c : Ω → ℝ) : Prop :=
  ∀ ⦃Γ A B : Type⦄ [Fintype Γ] [Fintype A] [Fintype B] {a : Γ → A} {b : Γ → B} {d : Γ → ℝ},
    Robust a b d → Robust (Prod.map x a) (Prod.map y b) (fun w ↦ c w.1 + d w.2)

omit [Fintype Ω] in
theorem Plan.inst {s₁ s₂ : Fintype Ω} (h : @Plan Ω X Y s₁ x y c) :
    @Plan Ω X Y s₂ x y c := by rwa [Subsingleton.elim s₂ s₁]

theorem Plan.flip (h : Plan x y c) : Plan y x c := by
  intro _ _ _ _ _ _ _ _ _ r
  exact (h r.flip).flip

theorem Plan.relabel {m : Ω ≃ Γ} (h : Plan a b d)
    (hx : Same m x a) (hy : Same m y b) (hs : ∀ w, c w = d (m w)) : Plan x y c := by
  intro W U V _ _ _ l r k t
  apply (h t).relabel (m := m.prodCongr (Equiv.refl W))
  · intro w z; simp [Prod.map,hx w.1 z.1]
  · intro w z; simp [Prod.map,hy w.1 z.1]
  · intro w; simp [hs]

private def onFirst (Γ : Type) (f : Ω → J) (i : J) :
    {w : Ω × Γ // f w.1 = i} ≃ {w // f w = i} × Γ where
  toFun w := (⟨w.val.1,w.property⟩,w.val.2)
  invFun v := ⟨(v.1.val,v.2),v.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype A] [Fintype B]

private theorem onFirst_plan
    (h : ∀ i, Nonempty {w // f w = i} → Plan (piece f i x) (piece f i y) (piece f i c))
    (r : Robust a b d) (i : J) (hi : Nonempty {w : Ω × Γ // f w.1 = i}) :
    Robust (piece (f ∘ Prod.fst) i (Prod.map x a)) (piece (f ∘ Prod.fst) i (Prod.map y b))
      (piece (f ∘ Prod.fst) i (fun w ↦ c w.1 + d w.2)) := by
  apply (h i (hi.map fun w ↦ (onFirst Γ f i w).1) r).relabel (m := onFirst Γ f i)
  · intro w z; rfl
  · intro w z; rfl
  · intro w; rfl

omit [Fintype A] in
private theorem surprise_first (f : Ω → J) (x : Ω → X) (a : Γ → A) (w : Ω × Γ) :
    surprise (f ∘ Prod.fst) (Prod.map x a) w = surprise f x w.1 := by
  have he : logCount (both (f ∘ Prod.fst) (Prod.map x a)) =
      logCount (Prod.map (both f x) a) := by
    apply logCount_equiv
    intro w z
    simp [both,Prod.map,and_assoc]
  rw [surprise,he,logCount_product,logCount_product,surprise]
  ring

theorem Plan.query (p : Ω → Bool) (u : X → Bool) (v : Y → Bool)
    (hf : ∀ w, (u (x w) && v (y w)) = p w)
    (h : ∀ i, Nonempty {w // p w = i} → Plan (piece p i x) (piece p i y) (piece p i c)) :
    Plan x y (fun w ↦ reward x y p w + c w) := by
  intro W U V _ _ _ l r k t
  have hr := Robust.query (p ∘ Prod.fst) (u ∘ Prod.fst) (v ∘ Prod.fst)
    (x := Prod.map x l) (y := Prod.map y r) (c := fun w ↦ c w.1 + k w.2)
    (fun w ↦ hf w.1) (fun i hi ↦ Robust.inst (onFirst_plan (f := p) (x := x)
      (y := y) (c := c) (fun i hi ↦ Plan.inst (h i hi)) t i hi))
  simpa only [reward,surprise_first,add_assoc] using hr

variable [Fintype X] [Fintype Y]

theorem Plan.disclose [Fintype J] (hl : Local x f)
    (h : ∀ i, Nonempty {w // f w = i} → Plan (piece f i x) (piece f i y) (piece f i c)) :
    Plan x y c := by
  intro W U V _ _ _ l r k t
  exact Robust.disclose (f := f ∘ Prod.fst)
    (fun _ _ hz ↦ hl _ _ (congrArg Prod.fst hz)) (onFirst_plan h t)

omit [Fintype X] [Fintype Y] in
private theorem Plan.singleton [Nonempty Ω] [Subsingleton Ω] : Plan x y (fun _ ↦ 0) := by
  intro W U V _ _ _ l r k t
  let m : Ω × W ≃ W := ⟨Prod.snd,fun w ↦ (Classical.arbitrary Ω,w),
    fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl,fun _ ↦ rfl⟩
  apply t.relabel (m := m)
  · intro w z; simp [Prod.map,m,Subsingleton.elim w.1 z.1]
  · intro w z; simp [Prod.map,m,Subsingleton.elim w.1 z.1]
  · intro w; simp [m]

theorem Plan.done (h : Joint x y) : Plan x y (fun _ ↦ 0) := by
  apply Plan.disclose (f := x) (fun _ _ ↦ id)
  intro i hi
  apply Plan.flip
  apply Plan.disclose (f := piece x i y) (fun _ _ ↦ id)
  intro j hj
  have : Subsingleton {w // piece x i y w = j} := by
    constructor
    intro w z
    apply Subtype.ext
    apply Subtype.ext
    exact h (Prod.ext (w.val.property.trans z.val.property.symm)
      (w.property.trans z.property.symm))
  exact Plan.singleton (x := piece (piece x i y) j (piece x i y))
    (y := piece (piece x i y) j (piece x i x))

theorem Plan.ask (h : Joint x y) (p : Ω → Bool) (u : X → Bool) (v : Y → Bool)
    (hf : ∀ w, (u (x w) && v (y w)) = p w) : Plan x y (reward x y p) := by
  simpa only [add_zero] using Plan.query p u v hf (c := fun _ ↦ 0)
    (fun i _ ↦ Plan.inst (Plan.done (h.on_piece p i)))

end TruthMines.BMC.Corner.Interleave
