module

public import TruthMines.Results.BinaryMultiplyingChannel.Free

/-!
# Regular covers by row subsets

A family of subsets may overlap, provided the same positive number of
subsets contains each sample and membership only depends on the left
observation. Use a private label to select a containing subset. After the
selection is known the label adds no information beyond the original
left observation. Thus the credit available on each subset can be earned
on the entire source with an auxiliary label.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {Ω X Y J K : Type} {x : Ω → X} {y : Ω → Y}

namespace Cover

variable {E : Ω → J → Prop} (e : ∀ w, K ≃ {j // E w j})

def flag (z : Ω × K) : J := (e z.1 z.2).val

def fibre (j : J) : {z // flag e z = j} ≃ {w // E w j} where
  toFun z := ⟨z.val.1, Eq.mp (congrArg (E z.val.1) z.property) (e z.val.1 z.val.2).property⟩
  invFun w := ⟨(w.val, (e w.val).symm ⟨j, w.property⟩), by simp [flag]⟩
  left_inv z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (e z.val.1).symm_apply_eq.mpr (Subtype.ext z.property.symm)
  right_inv _ := rfl

theorem left (he : ∀ w v, x w = x v → ∀ k, flag e (w, k) = flag e (v, k))
    (j : J) : Same (fibre e j) (piece (flag e) j (mark K x)) (branch (fun w ↦ E w j) x) := by
  rintro ⟨⟨w, k⟩, hw⟩ ⟨⟨v, l⟩, hv⟩
  change (x w, k) = (x v, l) ↔ x w = x v
  refine ⟨fun h ↦ congrArg Prod.fst h, fun h ↦ Prod.ext h ?_⟩
  exact (e v).injective (Subtype.ext ((he w v h k).symm.trans (hw.trans hv.symm)))

private theorem earn [Fintype Ω] [Nonempty Ω] [Fintype X] [Fintype Y] [Fintype J] [DecidableEq J]
    [Fintype K] [Nonempty K] (h : Joint x y)
    (he : ∀ w v, x w = x v → ∀ k, (e w k).val = (e v k).val)
    (r : ℝ) (hr : ∀ j, Nonempty {w // E w j} →
      r ≤ credit (branch (fun w ↦ E w j) x) (branch (fun w ↦ E w j) y)) : Earn x y r := by
  have hl : Local (mark K x) (flag e) := by
    rintro ⟨w, k⟩ ⟨v, l⟩ h₁
    change (x w, k) = (x v, l) at h₁
    obtain ⟨hw, rfl⟩ := Prod.mk.inj h₁
    exact he w v hw k
  refine ⟨⟨K, inferInstance, inferInstance⟩, ?_⟩
  refine le_trans (avg_const (α := Ω × K) r).symm.le
    ((h.marked K).free_avg (flag e) hl (fun _ ↦ r) ?_)
  intro j hj
  rw [credit_congr (fibre e j) (left e he j)
    (show Same (fibre e j) (piece (flag e) j (forget K y)) (branch (fun w ↦ E w j) y)
      from fun _ _ ↦ Iff.rfl)]
  exact hr j (hj.map (fibre e j))

end Cover

theorem Joint.cover [Fintype Ω] [Nonempty Ω] [Fintype X] [Fintype Y] [Fintype J]
    (h : Joint x y) (E : Ω → J → Prop) (hl : Local x E)
    (hpos : ∀ w, ∃ j, E w j)
    (hbal : ∀ w v, Fintype.card {j // E w j} = Fintype.card {j // E v j})
    (r : ℝ) (hr : ∀ j, Nonempty {w // E w j} →
      r ≤ credit (branch (fun w ↦ E w j) x) (branch (fun w ↦ E w j) y)) : Earn x y r := by
  let w₀ := Classical.arbitrary Ω
  let K := {j // E w₀ j}
  let enum (s : J → Prop) (hs : Fintype.card K = Fintype.card (Subtype s)) :
      K ≃ Subtype s := Fintype.equivOfCardEq hs
  obtain ⟨j, hj⟩ := hpos w₀
  have : Nonempty K := ⟨⟨j, hj⟩⟩
  apply Cover.earn (fun w ↦ enum (E w) (hbal w₀ w)) h _ r hr
  intro w v hw k
  generalize_proofs hp hq
  have he := hl _ _ hw
  revert hp
  rw [he]
  intro
  rfl

end TruthMines.BMC
