/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.LocalSum
import Mathlib.Tactic.FinCases

/-!
# Normalization on the integral open orbit

Only the empty table contributes at order zero. Its Weyl signs
are forced, so the value is one with no rescaling.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)

private def origin : Base := ⟨0,0,0,0⟩
private def emptyRaw : Raw := (0,1)

private lemma empty_count (i a : B) : Table.count 0 i a = 0 := by
  simp [Table.count,Table.margin,Table.tri,Table.single,Table.wedge,Table.pair]

private lemma empty_wt (i a : B) : emptyRaw.wt i a = descentExponents a := by
  change Table.count 0 i a + descentExponents a = _
  rw [empty_count,zero_add]

private lemma empty_anchor : emptyRaw.anchor := by
  have ho : emptyRaw.ordered := by
    rw [Raw.ordered_iff]
    intro i
    simp only [empty_wt]
    decide
  refine ⟨emptyRaw.usable_of_ordered ho (fun i => ?_),?_⟩
  · rw [Raw.u,empty_wt]
    exact Nat.zero_le _
  · simp [emptyRaw,Table.n,Table.tri]

private def firstAtom : Atom := ⟨emptyRaw,empty_anchor⟩

private lemma empty_tail (i : B) : emptyRaw.tail i = 0 := by
  rw [Raw.tail,Raw.u,Raw.v,empty_wt,empty_wt]
  exact Nat.zero_sub _

private lemma empty_alloc (i : B) : emptyRaw.alloc i = 0 :=
  Nat.eq_zero_of_le_zero (((emptyRaw.safe empty_anchor.1).limit i).trans_eq (empty_tail i))

private lemma empty_shift : emptyRaw.shift = 0 := by
  simp [Raw.shift,size,empty_alloc]

private lemma empty_point : emptyRaw.point = origin := by
  have hk (i : B) : emptyRaw.1.k i = 0 := by simp [emptyRaw,Table.k,Table.single]
  have hl (i : B) : emptyRaw.1.l i = 0 := by simp [emptyRaw,Table.l,Table.pair]
  simp [Raw.point,empty_alloc,empty_tail,empty_shift,hk,hl,origin,Pi.zero_def]

private lemma unique_zero (a : Atom) (ha : a.val.point = origin) : a = firstAtom := by
  have ht : a.val.1 = 0 := by
    funext b
    have he := entry_limit a.property b
    rw [ha,show origin.mass = 0 by simp [origin,Base.mass]] at he
    exact Nat.eq_zero_of_le_zero he
  apply Subtype.ext
  refine Prod.ext ht ?_
  change a.val.2 = 1
  funext i
  apply Equiv.ext
  intro j
  have hu := (a.val.orders a.property.1 i).2.2.1
  have hv := (a.val.orders a.property.1 i).2.2.2.2
  have hs := a.val.shift_sum i
  rw [ha] at hu hv
  simp only [origin,Pi.zero_apply,Raw.u,Raw.v,Raw.wt,ht,empty_count,zero_add,
    descentExponents] at hu hv
  unfold descentExponents at hs
  change a.val.2 i j = j
  fin_cases j <;> apply Fin.ext <;> simp <;> omega

private lemma pool_origin : pool origin = {firstAtom} := by
  ext a
  rw [mem_pool,Finset.mem_singleton]
  exact ⟨unique_zero a,fun h => h.symm ▸ empty_point⟩

public lemma basic_standard (A : Weights) : standard v (basic v A) := by
  intro w y d hy hd
  change basic v A origin w y d = 1
  rw [basic,pool_origin,Finset.sum_singleton]
  change emptyRaw.profile v A w y d = 1
  have he : ¬emptyRaw.early := by rw [emptyRaw.early_iff empty_anchor.1,empty_shift]; omega
  have hj (i : B) : emptyRaw.J i = 0 := by simp [Raw.J,empty_point,origin]
  have hb : y ∈ box v emptyRaw.J := by simpa [mem_box,hj] using hy
  have hm : emptyRaw.modulator A = 1 := by
    simp [Raw.modulator,emptyRaw,parity,Table.k,Table.l,Table.single,Table.pair]
  simp [Raw.profile,hb,Raw.shapeFunction,he,disk_apply,hd,Raw.amplitude,hm,
    empty_shift,empty_point,origin,hj]

end TruthMines.Results.TripleProductBasic
