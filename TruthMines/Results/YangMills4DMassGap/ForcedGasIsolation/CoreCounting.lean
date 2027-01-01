/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation.CoveredSplit
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Assign each bad-meeting polymer a distinct bad site

Within a disjoint core, a chosen point of each bad intersection is
distinct from every other chosen point. Encode the core into choices
indexed by the actual bad sites; the entirely empty choice is excluded
for a nonempty mandatory set.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation

open Finset
open TruthMines.Results.YangMills4DMassGap.MandatoryCover

variable {P X : Type*} [DecidableEq X]

private def optionWeight (w : P → ℝ) : Option P → ℝ
  | none => 1
  | some p => w p

/-- The exact positive majorant for nonempty mandatory cores.
No supposition of product independence of the original signed gas
is used; this is an injection into an overcounting family. -/
theorem forcedCores_weight_bound (polymers : Finset P) (support : P → Finset X)
    (bad : Finset X) (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) (hb : bad.Nonempty) :
    ∑ F ∈ forcedCores polymers support bad, ∏ p ∈ F, w p ≤
      (∏ x ∈ bad, (1 + ∑ p ∈ polymers.filter (fun p => x ∈ support p), w p)) - 1 := by
  classical
  let rep (p : P) : X := if h : ¬Disjoint (support p) bad then
    (Finset.not_disjoint_iff.mp h).choose else hb.choose
  have hr (p : P) (hp : ¬Disjoint (support p) bad) :
      rep p ∈ support p ∧ rep p ∈ bad := by
    simpa [rep,hp] using (Finset.not_disjoint_iff.mp hp).choose_spec
  let opts (x : X) : Finset (Option P) :=
    insert none ((polymers.filter (fun p => x ∈ support p)).map
      ⟨some,fun _ _ h => Option.some.inj h⟩)
  let choices := bad.pi opts
  let allEmpty : ∀ x ∈ bad, Option P := fun _ _ => none
  have he0 : allEmpty ∈ choices := by simp [choices,allEmpty,opts,mem_pi]
  let encode (F : Finset P) (x : X) (_ : x ∈ bad) : Option P :=
    if h : ∃ p ∈ F, rep p = x then some h.choose else none
  have hrepF {F : Finset P} (hF : F ∈ forcedCores polymers support bad) {p : P} (hp : p ∈ F) :=
    hr p ((mem_forcedCores.mp hF).2 p hp)
  have hinj {F : Finset P} (hF : F ∈ forcedCores polymers support bad)
      {p q : P} (hp : p ∈ F) (hq : q ∈ F) (he : rep p = rep q) : p = q := by
    by_contra hn
    have hdis := support_disjoint_of_indep
      ((mem_coverFamilies.mp (mem_forcedCores.mp hF).1).2.1) hp hq hn
    exact disjoint_left.mp hdis (hrepF hF hp).1 (he ▸ (hrepF hF hq).1)
  have hencode_rep {F : Finset P} (hF : F ∈ forcedCores polymers support bad) {p : P} (hp : p ∈ F) :
      encode F (rep p) (hrepF hF hp).2 = some p := by
    have he : ∃ q ∈ F, rep q = rep p := ⟨p,hp,rfl⟩
    simp only [encode,dite_eq_left he]
    congr 1
    exact hinj hF he.choose_spec.1 hp he.choose_spec.2
  have hencode_mem {F : Finset P} (hF : F ∈ forcedCores polymers support bad)
      {x : X} (hx : x ∈ bad) {p : P} (he : encode F x hx = some p) : p ∈ F ∧ rep p = x := by
    by_cases h : ∃ q ∈ F, rep q = x
    · simp only [encode,dite_eq_left h,Option.some.injEq] at he
      exact he ▸ h.choose_spec
    · simp [encode,h] at he
  have hc_in {F : Finset P} (hF : F ∈ forcedCores polymers support bad) : encode F ∈ choices := by
    change encode F ∈ bad.pi opts
    rw [mem_pi]
    intro x hx
    by_cases h : ∃ p ∈ F, rep p = x
    · have hp := h.choose_spec
      have hsub := (mem_coverFamilies.mp (mem_forcedCores.mp hF).1).1
      simp only [opts,encode,dite_eq_left h,mem_insert,Option.some_ne_none,mem_map,mem_filter,false_or]
      exact ⟨h.choose,⟨hsub hp.1,Eq.mp (congrArg (fun y => y ∈ support h.choose) hp.2) (hrepF hF hp.1).1⟩,rfl⟩
    · simp [encode,h,opts]
  have hc_ne {F : Finset P} (hF : F ∈ forcedCores polymers support bad) : encode F ≠ allEmpty := by
    obtain ⟨x,hx⟩ := hb
    obtain ⟨p,hp,_⟩ := mem_biUnion.mp ((mem_coverFamilies.mp (mem_forcedCores.mp hF).1).2.2 hx)
    intro he
    have hh := congrFun (congrFun he (rep p)) (hrepF hF hp).2
    rw [hencode_rep hF hp] at hh
    exact Option.some_ne_none _ hh
  have hc_inj : Set.InjOn encode (forcedCores polymers support bad : Set (Finset P)) := by
    intro F hF G hG he
    ext p
    constructor
    · intro hp
      have hh := hencode_rep hF hp
      rw [he] at hh
      exact (hencode_mem hG (hrepF hF hp).2 hh).1
    · intro hp
      have hh := hencode_rep hG hp
      rw [← he] at hh
      exact (hencode_mem hF (hrepF hG hp).2 hh).1
  let val (f : ∀ x ∈ bad, Option P) := ∏ x ∈ bad.attach, optionWeight w (f x.1 x.2)
  have hvalnon (f : ∀ x ∈ bad, Option P) : 0 ≤ val f := by
    unfold val
    exact prod_nonneg fun x _ => by cases f x.1 x.2 <;> simp [optionWeight,hw]
  have hval {F : Finset P} (hF : F ∈ forcedCores polymers support bad) :
      val (encode F) = ∏ p ∈ F, w p := by
    let S := bad.attach.filter (fun x => ∃ p ∈ F, rep p = x.1)
    calc
      _ = ∏ x ∈ S, optionWeight w (encode F x.1 x.2) := by
        dsimp [S]
        rw [prod_filter]
        unfold val
        refine prod_congr rfl fun x _ => ?_
        by_cases h : ∃ p ∈ F, rep p = x.1 <;> simp [encode,h,optionWeight]
      _ = _ := by
        symm
        refine prod_bij (fun p hp => ⟨rep p,(hrepF hF hp).2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          exact mem_filter.mpr ⟨mem_attach _ _,⟨p,hp,rfl⟩⟩
        · intro p hp q hq he
          exact hinj hF hp hq (congrArg Subtype.val he)
        · intro x hx
          obtain ⟨p,hp,he⟩ := (mem_filter.mp hx).2
          exact ⟨p,hp,Subtype.ext he⟩
        · intro p hp
          rw [hencode_rep hF hp]
          rfl
  have hsumopts (x : X) :
      ∑ o ∈ opts x, optionWeight w o =
        1 + ∑ p ∈ polymers.filter (fun p => x ∈ support p), w p := by
    simp [opts,optionWeight,Finset.sum_insert,Finset.sum_map]
    rfl
  have hprod : (∏ x ∈ bad, (1 + ∑ p ∈ polymers.filter (fun p => x ∈ support p), w p)) =
      ∑ f ∈ choices, val f := by
    simp_rw [← hsumopts]
    exact Finset.prod_sum _ _ _
  have hv0 : val allEmpty = 1 := by simp [val,allEmpty,optionWeight]
  calc
    _ = ∑ f ∈ (forcedCores polymers support bad).image encode, val f := by
      rw [sum_image hc_inj]
      exact sum_congr rfl fun F hF => (hval hF).symm
    _ ≤ ∑ f ∈ choices.erase allEmpty, val f := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun f _ _ => hvalnon f)
      intro f hf
      obtain ⟨F,hF,rfl⟩ := mem_image.mp hf
      exact mem_erase.mpr ⟨hc_ne hF,hc_in hF⟩
    _ = _ := by
      rw [hprod,← hv0,← sum_erase_add _ _ he0]
      ring

end TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation
