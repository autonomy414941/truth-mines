module

public import TruthMines.Results.BinaryMultiplyingChannel.Exchange

/-!
# Sampling a branch at fixed block length

Reserve `m` slots for the hits of a flag in a block of length `n`. If they
fit, exchange the hits with an independent uniform word of length `m` in
the branch alphabet. Otherwise leave both words alone. This is a permutation,
so the resulting length-`m` word is exactly uniform. Its two observations
can be formed locally with the flags and the padding alone.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω X : Type} {n m : ℕ}

namespace Padding

def hits (b : Fin n → Prop) : ℕ := #{i | b i}

def used (b : Fin n → Prop) (m : ℕ) (i : Fin n) : Prop := b i ∧ hits b ≤ m

theorem fits (b : Fin n → Prop) (m : ℕ) :
    Nonempty ({i // used b m i} ↪ Fin m) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, Fintype.card_subtype]
  by_cases h : hits b ≤ m
  · simp only [used, h, and_true]
    exact h
  · simp [used, h]

def slot (b : Fin n → Prop) (m : ℕ) : {i // used b m i} ↪ Fin m :=
  Classical.choice (fits b m)

def pack (b : Fin n → Prop) (a : Word X n) (u : Word X m) : Word X m :=
  Function.extend (slot b m) (fun i ↦ a i.val) u

private theorem at_slot (b : Fin n → Prop) (a : Word X n) (u : Word X m)
    (i : {i // used b m i}) : pack b a u (slot b m i) = a i.val :=
  (slot b m).injective.extend_apply _ _ i

private theorem outside (b : Fin n → Prop) (a : Word X n) (u : Word X m)
    (j : Fin m) (h : ¬∃ i, slot b m i = j) : pack b a u j = u j :=
  Function.extend_apply' _ _ _ h

def readSlots (b : Fin n → Prop) (v : Word X m) : Word (Option X) n :=
  fun i ↦ if h : used b m i then some (v (slot b m ⟨i, h⟩)) else none

def select (P : Ω → Prop) (w : Word Ω n) : Word (Option Ω) n :=
  fun i ↦ if P (w i) then some (w i) else none

variable (P : Ω → Prop) [Nonempty {w // P w}]

def liftHit (w : Ω) : {w // P w} :=
  if h : P w then ⟨w, h⟩ else Classical.arbitrary _

private def replace (w : Word Ω n) (u : Word {w // P w} m) : Word Ω n :=
  fun i ↦ if h : used (P ∘ w) m i then (u (slot (P ∘ w) m ⟨i, h⟩)).val else w i

omit [Nonempty {w // P w}] in
private theorem same_mask (w : Word Ω n) (u : Word {w // P w} m) :
    P ∘ replace P w u = P ∘ w := by
  funext i
  simp only [Function.comp_apply, replace]
  split
  next h => exact propext (iff_of_true (Subtype.property _) h.1)
  rfl

def draw (w : Word Ω n) (u : Word {w // P w} m) : Word {w // P w} m :=
  pack (P ∘ w) (liftHit P ∘ w) u

private theorem double_replace (w : Word Ω n) (u : Word {w // P w} m) :
    replace P (replace P w u) (draw P w u) = w := by
  funext i
  unfold replace
  change (if h : used (P ∘ replace P w u) m i then
    (draw P w u (slot (P ∘ replace P w u) m ⟨i, h⟩)).val else replace P w u i) = _
  rw [same_mask]
  by_cases h : used (P ∘ w) m i
  · rw [dite_eq_left h, draw, at_slot]
    simp [liftHit, show P (w i) from h.1]
  · rw [dite_eq_right h, replace, dite_eq_right h]

private theorem double_draw (w : Word Ω n) (u : Word {w // P w} m) :
    draw P (replace P w u) (draw P w u) = u := by
  funext j
  rw [draw, same_mask]
  by_cases h : ∃ i, slot (P ∘ w) m i = j
  · obtain ⟨i, rfl⟩ := h
    rw [at_slot, Function.comp_apply, replace, dite_eq_left i.property]
    rw [liftHit, dite_eq_left (Subtype.property _)]
  · rw [outside _ _ _ _ h, draw, outside _ _ _ _ h]

private def swapHits : Equiv.Perm (Word Ω n × Word {w // P w} m) :=
  Function.Involutive.toPerm (fun z ↦ (replace P z.1 z.2, draw P z.1 z.2))
    (fun z ↦ Prod.ext (double_replace P z.1 z.2) (double_draw P z.1 z.2))

theorem uniform_draw [Fintype Ω] [Nonempty Ω] :
    Uniform (fun z : Word Ω n × Word {w // P w} m ↦ draw P z.1 z.2) := by
  intro f
  refine (uniform_equiv (swapHits P) (fun z ↦ f z.2)).trans ?_
  rw [avg_prod]
  simp

theorem observe (x : Ω → X) (w : Word Ω n) (u : Word {w // P w} m) :
    pack (P ∘ w) (x ∘ w) (x ∘ Subtype.val ∘ u) = x ∘ Subtype.val ∘ draw P w u := by
  funext j
  by_cases h : ∃ i, slot (P ∘ w) m i = j
  · obtain ⟨i, rfl⟩ := h
    rw [at_slot, Function.comp_apply, Function.comp_apply, Function.comp_apply, draw, at_slot]
    simp [liftHit, show P (w i.val) from i.property.1]
  · rw [outside _ _ _ _ h, Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply, draw, outside _ _ _ _ h]

theorem recover (w : Word Ω n) (u : Word {w // P w} m) (h : hits (P ∘ w) ≤ m) :
    readSlots (P ∘ w) (Subtype.val ∘ draw P w u) = select P w := by
  funext i
  by_cases hi : P (w i)
  · rw [readSlots, dite_eq_left (show used (P ∘ w) m i from ⟨hi, h⟩), Function.comp_apply,
      draw, at_slot]
    simp [select, liftHit, hi]
  · simp [readSlots, used, hi, select]

end Padding

end TruthMines.BMC
