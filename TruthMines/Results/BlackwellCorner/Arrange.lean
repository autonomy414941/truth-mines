module

public import TruthMines.Results.BlackwellCorner.Reblock

/-!
# Private ordering of the marked coordinates

The regular covers from the symmetric coding argument work also with
unequal payloads. Here the label used to select a containing set is
immediately absorbed by the independent-message part of a trade.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω Γ X Y J K I : Type} {x : Ω → X} {y : Ω → Y}
  {n : ℕ} {P : Point} {t r s : ℝ}

theorem free_const [Fintype Ω] [Nonempty Ω] [Fintype J] {f : Ω → J} (hl : Local x f)
    (h : ∀ j, Nonempty {w // f w = j} → Gain P (piece f j x) (piece f j y) t r s) :
    Gain P x y t r s := by
  have hh := free (u := fun _ ↦ t) (l := fun _ ↦ r) (m := fun _ ↦ s) hl h
  simpa only [portion_average, Function.comp_def, avg_const] using hh

open Cover in
private theorem labelled [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K] [Fintype J]
    {E : Ω → J → Prop} (e : ∀ w, K ≃ {j // E w j})
    (he : ∀ w v, x w = x v → ∀ k, (e w k).val = (e v k).val)
    (h : ∀ j, Nonempty {w // E w j} →
      Gain P (branch (fun w ↦ E w j) x) (branch (fun w ↦ E w j) y) t r s) :
    Gain P x y t r s := by
  have hl : Local (mark K x) (flag e) := by
    rintro ⟨w, k⟩ ⟨v, l⟩ h₁
    obtain ⟨hw,rfl⟩ := Prod.mk.inj (show (x w, k) = (x v, l) from h₁)
    exact he w v hw k
  apply Gain.unmark (Γ := K)
  apply free_const hl
  intro j hj
  exact (h j (hj.map (fibre e j))).relabel (Cover.left e he j) (fun _ _ ↦ Iff.rfl)

theorem cover [Fintype Ω] [Nonempty Ω] [Fintype J]
    (E : Ω → J → Prop) (hl : Local x E) (hpos : ∀ w, ∃ j, E w j)
    (hbal : ∀ w v, Fintype.card {j // E w j} = Fintype.card {j // E v j})
    (h : ∀ j, Nonempty {w // E w j} →
      Gain P (branch (fun w ↦ E w j) x) (branch (fun w ↦ E w j) y) t r s) :
    Gain P x y t r s := by
  let w₀ := Classical.arbitrary Ω
  let K := {j // E w₀ j}
  let enum (S : J → Prop) (hs : Fintype.card K = Fintype.card (Subtype S)) :
      K ≃ Subtype S := Fintype.equivOfCardEq hs
  obtain ⟨j,hj⟩ := hpos w₀
  have : Nonempty K := ⟨⟨j,hj⟩⟩
  apply labelled (fun w ↦ enum (E w) (hbal w₀ w)) _ h
  intro w v hw k
  generalize_proofs hp hq
  have he := hl _ _ hw
  revert hp
  rw [he]
  intro
  rfl

open Rearrange in
theorem arrange [Fintype Ω] [Fintype I] [DecidableEq I] (F : Ω → Prop) (hl : Local x F)
    (k : Fin (n+1)) (hk : Nonempty {w : Word Ω n // level F w = k})
    (T : (I → Prop) → Prop) (hc : Fintype.card I = n) (hpos : ∃ b, T b)
    (ht : ∀ b, T b → weight b = k.val)
    (h : Gain P (branch (template F T) (atIndices I x))
      (branch (template F T) (atIndices I y)) t r s) :
    Gain P (piece (level F) k (block n x)) (piece (level F) k (block n y)) t r s := by
  apply Gain.inst (s₁ := inferInstance)
  apply cover (valid F T k) _ _ (balanced F T k)
  · intro e he
    exact h.relabel (same F T k ht e x) (same F T k ht e y)
  · intro w v hw
    have hu : F ∘ w.val = F ∘ v.val := hl.block_map n _ _ hw
    funext e
    unfold valid
    rw [hu]
  · intro w
    obtain ⟨b,hb⟩ := hpos
    obtain ⟨e,he⟩ := Rearrange.align (p := b) (q := F ∘ w.val) (hc.trans (Fintype.card_fin n).symm)
      ((ht _ hb).trans (congrArg Fin.val w.property.symm))
    exact ⟨e, by rw [valid,he]; exact hb⟩

end TruthMines.BMC.Corner
