module

public import TruthMines.Results.Martin.Lookup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # A strict majority with abstentions -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


variable {I : Type} [Fintype I]

def wins (v : I → Option Bit) (b : Bit) :=
  Fintype.card I < 2 * (Finset.univ.filter fun s => v s = some b).card

def vote (v : I → Option Bit) : Option Bit :=
  if h : ∃ b, wins v b then some h.choose else none

def few (p : I → Prop) :=
  2 * (Finset.univ.filter fun s => ¬ p s).card < Fintype.card I

theorem few.sound {p : I → Prop} (hp : few p) {v : I → Option Bit} {b : Bit}
    (hv : ∀ i, p i → v i = none ∨ v i = some b) :
    vote v = none ∨ vote v = some b := by
  unfold vote
  split
  next h =>
    right
    congr 1
    by_contra hn
    have hh := h.choose_spec
    have hc : (Finset.univ.filter fun s => v s = some h.choose).card ≤
        (Finset.univ.filter fun s => ¬ p s).card := by
      apply Finset.card_le_card
      apply Finset.monotone_filter_right
      intro i _ hi hpi
      specialize hv i hpi
      simp [hi,hn] at hv
    unfold few at hp
    exact (not_lt.mpr (le_trans (Nat.mul_le_mul_left 2 hc) hp.le)) hh
  next => exact Or.inl rfl

theorem few.complete {p : I → Prop} (hp : few p) {v : I → Option Bit} {b : Bit}
    (hv : ∀ i, p i → v i = some b) : vote v = some b := by
  have hw : wins v b := by
    have hh := Finset.card_filter_add_card_filter_not (s:=Finset.univ) p
    have hc := Finset.card_le_card (Finset.monotone_filter_right Finset.univ
      (p:=p) (q:=fun i => v i = some b) (fun i _ => hv i))
    rw [Finset.card_univ] at hh
    unfold few at hp
    unfold wins
    omega
  refine (hp.sound (v:=v) (b:=b) (fun i hi => Or.inr (hv i hi))).resolve_left ?_
  simp [vote,show ∃ a, wins v a from ⟨b,hw⟩]

theorem few_children {U : Set X} {k : ℕ} {x y : X}
    (hx : x ∈ safe k U) (hy : y ∈ safe k U) :
    few (fun s => child k s x ∈ safe k U ∧ child k s y ∈ safe k U) := by
  let good (s : Path k) := child k s x ∈ safe k U ∧ child k s y ∈ safe k U
  have hc : (Finset.univ.filter fun s => ¬ good s).card ≤
      (Finset.univ.filter fun s => child k s x ∉ safe k U).card +
      (Finset.univ.filter fun s => child k s y ∉ safe k U).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and] at *
    unfold good at hi
    tauto
  have ha := safe_children hx
  have hb := safe_children hy
  refine lt_of_le_of_lt (le_trans ?_ (Nat.mul_le_mul_left 2 hc)) (by omega)
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro s hs
  simpa [good] using hs

end TruthMines.Results.Martin
