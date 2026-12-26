module

public import TruthMines.Results.BlackwellInterleave.Profit

/-!
# Branch accounting with total gain

Sum the two directional payloads and keep their average over a
disclosure. At a paid split also collect both conditional entropies
of the output, subtracting the price of one use.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical

open Sharp
open TruthMines.Core.InformationTheory.UniformAverage

variable {Ω X Y J : Type} [Fintype Ω] [Nonempty Ω] [Fintype J]
  {x : Ω → X} {y : Ω → Y} {f : Ω → J} {d : ℝ} {g : J → ℝ}

private theorem split {t r s : ℝ} (ht : 0 ≤ t)
    (h : Deal refPoint (fun n ↦ block n x) (fun n ↦ block n y) (state x f) (state y f) t r s)
    (j : ∀ i, Nonempty {w // f w = i} → Profit (piece f i x) (piece f i y) (g i)) :
    Profit x y (r+avg (surprise f y)+(s+avg (surprise f x))-toll*t + avg (g ∘ f)) := by
  unfold Profit at j
  choose! u a b hu ha hb using j
  have hh := split_gain (u := u) (l := a) (m := b) h ha
  rw [portion_average,portion_average,portion_average] at hh
  have hn (w : Ω) : Nonempty {v // f v = f w} := ⟨w,rfl⟩
  have hr := avg_mono (fun w ↦ hb (f w) (hn w))
  rw [avg_sub (fun w ↦ a (f w) + b (f w)) (fun w ↦ toll * u (f w)),
    avg_add (fun w ↦ a (f w)) (fun w ↦ b (f w)),avg_const_mul] at hr
  refine ⟨_,_,_,add_nonneg ht (avg_nonneg fun w ↦ hu _ (hn w)),hh,?_⟩
  simp only [Function.comp_def]
  linarith

theorem Profit.disclose (hl : Local x f)
    (j : ∀ i, Nonempty {w // f w = i} → Profit (piece f i x) (piece f i y) (g i)) :
    Profit x y (avg (g ∘ f)) := by
  simpa only [local_zero hl,neg_add_cancel,zero_add,mul_zero,sub_zero] using
    split le_rfl (Corner.disclose refPoint hl y) j

theorem Profit.constant (hl : Local x f)
    (j : ∀ i, Nonempty {w // f w = i} → Profit (piece f i x) (piece f i y) d) :
    Profit x y d := by
  simpa only [Function.comp_def,avg_const] using Profit.disclose (g := fun _ ↦ d) hl j

theorem Profit.query (e : Ω → Bool) (u : X → Bool) (v : Y → Bool)
    (hf : ∀ w, (u (x w) && v (y w)) = e w) {k : Bool → ℝ}
    (j : ∀ i, Nonempty {w // e w = i} → Profit (piece e i x) (piece e i y) (k i)) :
    Profit x y (avg (surprise e x) + avg (surprise e y) - toll + avg (k ∘ e)) := by
  apply (split (g := k) zero_le_one (paid refPoint x y e u v hf)
    (fun i hi ↦ Profit.inst (j i hi))).mono
  linarith

theorem Profit.ask [Fintype X] [Fintype Y] (hj : Joint x y)
    (e : Ω → Bool) (u : X → Bool) (v : Y → Bool)
    (hf : ∀ w, (u (x w) && v (y w)) = e w) :
    Profit x y (avg (surprise e x) + avg (surprise e y) - toll) := by
  simpa only [Function.comp_def,avg_const,add_zero] using Profit.query e u v hf
    (k := fun _ ↦ 0) (fun i _ ↦ Profit.inst (Profit.zero (hj.on_piece e i)))

theorem Profit.cover (E : Ω → J → Prop) (hl : Local x E) (hpos : ∀ w, ∃ j, E w j)
    (hbal : ∀ w v, Fintype.card {j // E w j} = Fintype.card {j // E v j})
    (h : ∀ j, Nonempty {w // E w j} →
      Profit (branch (fun w ↦ E w j) x) (branch (fun w ↦ E w j) y) d) :
    Profit x y d := by
  let w₀ := Classical.arbitrary Ω
  let K := {j // E w₀ j}
  let enum (S : J → Prop) (hs : Fintype.card K = Fintype.card (Subtype S)) :
      K ≃ Subtype S := Fintype.equivOfCardEq hs
  obtain ⟨j,hj⟩ := hpos w₀
  have : Nonempty K := ⟨⟨j,hj⟩⟩
  let e (w : Ω) := enum (E w) (hbal w₀ w)
  have he (w v : Ω) (hw : x w = x v) (k : K) :
      (e w k).val = (e v k).val := by
    unfold e
    generalize_proofs hp hq
    have hh := hl _ _ hw
    revert hp
    rw [hh]
    intro
    rfl
  have hc : Local (mark K x) (Cover.flag e) := by
    rintro ⟨w,k⟩ ⟨v,l⟩ h₁
    obtain ⟨hw,rfl⟩ := Prod.mk.inj (show (x w,k) = (x v,l) from h₁)
    exact he w v hw k
  apply Profit.unmark (Γ := K)
  apply Profit.constant hc
  intro i hi
  exact (h i (hi.map (Cover.fibre e i))).relabel (Cover.left e he i) (fun _ _ ↦ Iff.rfl)

end TruthMines.BMC.Corner.Interleave
