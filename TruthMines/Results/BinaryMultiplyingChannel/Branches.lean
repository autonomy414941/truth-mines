module

public import TruthMines.Results.BinaryMultiplyingChannel.Information

/-!
# Lower bounds on individual branches

When only some of the outputs of a flag will be used, all remaining
branches can be handled by direct compression. A bijective parametrization
of a branch gives its total credit in convenient coordinates.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset
open scoped Classical

variable {Ω Γ X Y A B : Type} {x : Ω → X} {y : Ω → Y}

def branchEquiv {P : Ω → Prop} (e : Γ → Ω) (he : Function.Injective e)
    (hp : ∀ v, P (e v)) (hs : ∀ w, P w → ∃ v, e v = w) : Γ ≃ Subtype P :=
  Equiv.ofBijective (fun v ↦ ⟨e v, hp v⟩)
    ⟨fun _ _ h ↦ he (congrArg Subtype.val h), fun w ↦
      (hs w.val w.property).imp (fun _ q ↦ Subtype.ext q)⟩

@[simp] theorem mass_prod (X Y : Type) [Fintype X] [Fintype Y] :
    mass (X × Y) = mass X * mass Y := by simp [mass]

@[simp] theorem mass_sum (X Y : Type) [Fintype X] [Fintype Y] :
    mass (X ⊕ Y) = mass X + mass Y := by simp [mass]

theorem mass_equiv [Fintype Ω] [Fintype Γ] (e : Ω ≃ Γ) : mass Ω = mass Γ :=
  congrArg _ (Fintype.card_congr e)

variable [Fintype Ω] [Fintype X] [Fintype Y]

theorem Joint.paid_keep (h : Joint x y) (f : Ω → Bool)
    (u : X → Bool) (v : Y → Bool) (hf : ∀ w, (u (x w) && v (y w)) = f w)
    (b : Bool) {s t : ℝ} (hs : s ≤ info f x) (ht : t ≤ info f y) :
    total (piece f b x) (piece f b y) + price * (s + t) - 2 * mass Ω ≤ total x y := by
  refine le_trans ?_ (h.paid f u v hf)
  refine sub_le_sub ?_ le_rfl
  exact add_le_add (single_le_sum (f := fun b ↦ total (piece f b x) (piece f b y))
    (fun j _ ↦ (h.on_piece f j).nonneg) (mem_univ b))
    (mul_le_mul_of_nonneg_left (add_le_add hs ht) price_nonneg)

theorem Joint.paid_only (h : Joint x y) (f : Ω → Bool)
    (u : X → Bool) (v : Y → Bool) (hf : ∀ w, (u (x w) && v (y w)) = f w)
    {s t : ℝ} (hs : s ≤ info f x) (ht : t ≤ info f y) :
    price * (s + t) - 2 * mass Ω ≤ total x y := by
  have hh := h.paid_keep f u v hf true hs ht
  linarith [(h.on_piece f true).nonneg]

theorem Joint.free_keep (h : Joint x y) (f : Ω → Bool) (hl : Local x f) (b : Bool) :
    total (piece f b x) (piece f b y) ≤ total x y :=
  (single_le_sum (f := fun j ↦ total (piece f j x) (piece f j y))
    (fun j _ ↦ (h.on_piece f j).nonneg) (mem_univ b)).trans (h.free f hl)

theorem Joint.keep_right (h : Joint x y) (f : Ω → Bool) (hl : Local y f) (b : Bool) :
    total (piece f b x) (piece f b y) ≤ total x y := by
  rw [total_swap, total_swap x]
  exact h.swap.free_keep f hl b

end TruthMines.BMC
