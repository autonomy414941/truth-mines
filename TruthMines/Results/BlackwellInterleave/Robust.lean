module

public import TruthMines.Results.BlackwellInterleave.Penalty

/-!
# A payoff valid after any restriction

A pointwise score is valid if its mean is achievable after subtracting
the two log-count drops. This convention telescopes through a paid
query. A local disclosure can only reduce each mean drop.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical

open Sharp
open TruthMines.Core.InformationTheory.UniformAverage

variable {W Ω Γ X Y A B J : Type} [Fintype W] [Fintype Ω] [Fintype Γ] [Fintype J]
  {x : Ω → X} {y : Ω → Y} {a : Γ → A} {b : Γ → B} {f : Ω → J}
  {c : Ω → ℝ} {d : Γ → ℝ}

def net (x : Ω → X) (y : Ω → Y) (c : Ω → ℝ) (e : W → Ω) (w : W) :=
  c (e w) - dropAt x e w - dropAt y e w

theorem avg_net (x : Ω → X) (y : Ω → Y) (c : Ω → ℝ) (e : W → Ω) :
    avg (net x y c e) = avg (c ∘ e) - avg (dropAt x e) - avg (dropAt y e) := by
  rw [← avg_sub,← avg_sub]
  rfl

def Robust (x : Ω → X) (y : Ω → Y) (c : Ω → ℝ) : Prop :=
  ∀ ⦃W : Type⦄ [Fintype W] [Nonempty W] (e : W → Ω), Function.Injective e →
    Profit (x ∘ e) (y ∘ e) (avg (net x y c e))

omit [Fintype Ω] in
theorem Robust.inst {s₁ s₂ : Fintype Ω} (h : @Robust Ω X Y s₁ x y c) :
    @Robust Ω X Y s₂ x y c := by rwa [Subsingleton.elim s₂ s₁]

theorem Robust.flip (h : Robust x y c) : Robust y x c := by
  intro W _ _ e he
  apply (h e he).flip.mono
  rw [avg_net,avg_net]
  linarith

theorem Robust.relabel {m : Ω ≃ Γ} (h : Robust a b d)
    (hx : Same m x a) (hy : Same m y b) (hs : ∀ w, c w = d (m w)) : Robust x y c := by
  intro W _ _ e he
  have ha : Same (Equiv.refl W) (x ∘ e) (a ∘ (m ∘ e)) := fun i j ↦ hx _ _
  have hb : Same (Equiv.refl W) (y ∘ e) (b ∘ (m ∘ e)) := fun i j ↦ hy _ _
  apply ((h _ (m.injective.comp he)).relabel ha hb).mono
  apply avg_mono
  intro w
  rw [net,net,hs,dropAt,dropAt,dropAt,dropAt,hx.logCount_eq,hy.logCount_eq,
    ha.logCount_eq,hb.logCount_eq]
  exact le_rfl

omit [Fintype J] in
private theorem log_piece (f : Ω → J) (i : J) (x : Ω → X) (v : {w // f w = i}) :
    logCount (piece f i x) v = logCount (both f x) v.val := by
  rw [logCount,count_piece,logCount]
  simp [both,piece,branch,v.property]

theorem Robust.split [Nonempty W] (h : ∀ i, Nonempty {w // f w = i} →
      Robust (piece f i x) (piece f i y) (piece f i c))
    {e : W → Ω} (he : Function.Injective e) :
    ∃ g : J → ℝ, avg (g ∘ (f ∘ e)) = avg (net (both f x) (both f y) c e) ∧
    ∀ i, Nonempty {w // (f ∘ e) w = i} → Profit (piece (f ∘ e) i (x ∘ e))
      (piece (f ∘ e) i (y ∘ e)) (g i) := by
  refine ⟨_,mean_pieces (f ∘ e) _,?_⟩
  intro i hi
  let l (w : {w // (f ∘ e) w = i}) : {w // f w = i} := ⟨e w.val,w.property⟩
  have hl : Function.Injective l := fun _ _ ht ↦ Subtype.ext (he (congrArg Subtype.val ht))
  refine (h i (hi.map l) l hl).mono (avg_mono ?_)
  intro w
  change net (both f x) (both f y) c e w.val ≤ _
  rw [net,net,dropAt,dropAt,dropAt,dropAt,log_piece,log_piece]
  change _ ≤ c (e w.val) - (_ - logCount (piece (f ∘ e) i (x ∘ e)) w) -
    (_ - logCount (piece (f ∘ e) i (y ∘ e)) w)
  rw [log_piece,log_piece]
  exact le_rfl

theorem Robust.disclose [Fintype X] [Fintype Y] (hl : Local x f)
    (h : ∀ i, Nonempty {w // f w = i} → Robust (piece f i x) (piece f i y) (piece f i c)) :
    Robust x y c := by
  intro W _ _ e he
  obtain ⟨g,hg,hp⟩ := Robust.split h he
  apply (Profit.disclose (show Local (x ∘ e) (f ∘ e) from fun _ _ ↦ hl _ _) hp).mono
  rw [hg,avg_net,avg_net]
  exact sub_le_sub (sub_le_sub_left (dropAt_refine f x e) _) (dropAt_refine f y e)

def reward (x : Ω → X) (y : Ω → Y) (f : Ω → Bool) (w : Ω) :=
  surprise f x w + surprise f y w - toll

theorem Robust.query (p : Ω → Bool) (u : X → Bool) (v : Y → Bool)
    (hf : ∀ w, (u (x w) && v (y w)) = p w)
    (h : ∀ i, Nonempty {w // p w = i} → Robust (piece p i x) (piece p i y) (piece p i c)) :
    Robust x y (fun w ↦ reward x y p w + c w) := by
  intro W _ _ e he
  obtain ⟨g,hg,hp⟩ := Robust.split (f := p) (x := x) (y := y) (c := c)
    (fun i hi ↦ Robust.inst (h i hi)) he
  apply (Profit.query (p ∘ e) u v (fun _ ↦ hf _) (k := g)
    (fun i hi ↦ Profit.inst (hp i hi))).mono
  rw [hg,← avg_add,← avg_const (α := W) toll,← avg_sub,← avg_add]
  apply avg_mono
  intro w
  simp only [net,reward,surprise,dropAt]
  change _ ≤ logCount (x ∘ e) w - logCount (both p x ∘ e) w +
    (logCount (y ∘ e) w - logCount (both p y ∘ e) w) - toll + _
  exact le_of_eq (by ring)

end TruthMines.BMC.Corner.Interleave
