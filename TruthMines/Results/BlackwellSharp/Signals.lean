module

public import TruthMines.Results.BlackwellSharp.Tickets

/-!
# Counting a query and retaining its conditional sources

The additional right label supplies private randomness when sending an
unforced bit. Its full contents are charged in the original message
rates just as for supplementary data on the left.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω Γ X Y : Type} [Fintype Ω] [Nonempty Ω] [Fintype Γ] [Nonempty Γ]
  {Z : Ticket} {P : Point} {x : Ω → X} {y : Ω → Y} {t : ℝ}

private def reorder (Ω K : Type) (L R : Labels) (n : ℕ) :
    (Word Ω n × L.type × Word K n × R.type) ≃ Source (Word (Ω × K) n) L R where
  toFun w := (fun i ↦ (w.1 i,w.2.2.1 i),w.2.1,w.2.2.2)
  invFun v := (Prod.fst ∘ v.1,v.2.1,Prod.snd ∘ v.1,v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem Use.unmarkR (h : Use Z P (forget Γ x) (mark Γ y) t) : Use Z P x y t := by
  have hc : logCount (forget Γ x) = logCount (Prod.map x (fun _ : Γ ↦ ())) := by
    apply logCount_equiv
    intro i j
    simp [forget, Prod.map]
  have he : logCount (fun _ : Γ ↦ ()) = fun _ ↦ log (mass Γ) := by
    funext w
    simp [logCount,count,mass]
  have hi : logCount (id : Γ → _) = fun _ ↦ 0 := by
    funext w
    rw [logCount,count_inj Function.injective_id]
    norm_num
  unfold Use Gain mark at h
  rw [hc,avg_logCount_product,avg_logCount_product,he,hi,avg_const,avg_const] at h
  intro δ hδ
  obtain ⟨q,L,R,hq,hL,hR,hm⟩ := h δ hδ
  refine ⟨q,_,_,hq,hL.mono (by linarith),((load_words Γ).pair hR).mono (by linarith),?_⟩
  intro u hu ε hε
  filter_upwards [hm u hu ε hε] with n hn
  obtain ⟨k,hk,hz⟩ := hn
  have j := Does.pull hz (uniform_equiv (reorder Ω Γ (L n) (R n) n))
  have hj := j.pre
    (c := left (block n x) (L n) (pair (words Γ n) (R n)))
    (d := right (block n y) (L n) (pair (words Γ n) (R n)))
    id (fun w ↦ (fun i ↦ (w.1 i,w.2.1 i),w.2.2)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact ⟨k,hk,hj.post (fun _ w ↦ (Prod.fst ∘ w.1,Prod.snd ∘ w.1,w.2))
    (fun _ w ↦ (Prod.fst ∘ w.1,w.2)) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

theorem plus_query (f : Ω → Bool) (u : X → Bool) (v : Y → Bool)
    (hf : ∀ w, (u (x w) && v (y w)) = f w)
    (h₁ : Z.forward ≤ avg (surprise f y)) (h₂ : Z.reverse ≤ avg (surprise f x))
    {g : Bool → ℝ}
    (h : ∀ d, Nonempty {w // f w = d} → Use Z P (piece f d x) (piece f d y) (g d)) :
    Use Z P x y (1 + avg (g ∘ f)) := by
  have hh := split_gain (u := g) (l := fun d ↦ g d*Z.forward) (m := fun d ↦ g d*Z.reverse)
    (paid P x y f u v hf) (fun d hd ↦ Gain.inst (h d hd))
  simp_rw [← mul_assoc,← sum_mul,portion_average] at hh
  exact hh.mono le_rfl (by linarith) (by linarith)

/-- A disclosure that may be computed from the left observation,
with a constant yield for every value. -/
theorem left_same {J : Type} [Fintype J] {f : Ω → J} (hf : Local x f)
    (h : ∀ i, Nonempty {w // f w = i} → Use Z P (piece f i x) (piece f i y) t) :
    Use Z P x y t := free_const hf h

end TruthMines.BMC.Corner.Sharp
