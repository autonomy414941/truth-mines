-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.S4PairPartition
public import TruthMines.Core.NumberTheory.Arith.Artin.CosetFixedPoints
public import Mathlib.GroupTheory.Index

/-!
# The quadratic permutation-character relation for a quartic field

The three unsigned partition lines and their six signed orientations are
genuine finite permutation sets. For a transitive subgroup of S₄ each
unsigned orbit lifts to a single signed orbit with an index-two stabilizer.
Their permutation-character difference is the augmentation character of
the natural action on four letters.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical
open MulAction

namespace TruthMines.Results.GL4BeyondEndoscopy

private def pairLine4 (g : Equiv.Perm (Fin 4)) (k : Fin 3) : Fin 3 :=
  if s4PairMatrix g 0 k ≠ 0 then 0 else
    if s4PairMatrix g 1 k ≠ 0 then 1 else 2

private def orientedLine4 (g : Equiv.Perm (Fin 4)) (x : Fin 3 × Bool) : Fin 3 × Bool :=
  (pairLine4 g x.1, if s4PairMatrix g (pairLine4 g x.1) x.1 = 1 then x.2 else !x.2)

private theorem pairLine4_one (k : Fin 3) :
    pairLine4 1 k = k := by
  revert k
  decide

private theorem pairLine4_mul (g h : Equiv.Perm (Fin 4)) (k : Fin 3) :
    pairLine4 (g * h) k = pairLine4 g (pairLine4 h k) := by
  revert g h k
  decide

private theorem orientedLine4_one (x : Fin 3 × Bool) :
    orientedLine4 1 x = x := by
  revert x
  decide

private theorem pairLine4_entry (g : Equiv.Perm (Fin 4)) (k : Fin 3) :
    s4PairMatrix g (pairLine4 g k) k = 1 ∨ s4PairMatrix g (pairLine4 g k) k = -1 := by
  revert g k
  decide

private theorem pairLine4_entry_other (g : Equiv.Perm (Fin 4)) (k j : Fin 3)
    (hj : j ≠ pairLine4 g k) : s4PairMatrix g j k = 0 := by
  revert g k j
  decide

private theorem pairLine4_entry_mul (g h : Equiv.Perm (Fin 4)) (k : Fin 3) :
    s4PairMatrix (g * h) (pairLine4 (g * h) k) k =
      s4PairMatrix g (pairLine4 g (pairLine4 h k)) (pairLine4 h k) *
        s4PairMatrix h (pairLine4 h k) k := by
  rw [s4PairMatrix_mul, pairLine4_mul, Matrix.mul_apply]
  exact Finset.sum_eq_single (pairLine4 h k)
    (fun j _ hj => by rw [pairLine4_entry_other h k j hj, mul_zero])
    (fun h => False.elim (h (Finset.mem_univ _)))

private theorem orientedLine4_mul (g h : Equiv.Perm (Fin 4)) (x : Fin 3 × Bool) :
    orientedLine4 (g * h) x = orientedLine4 g (orientedLine4 h x) := by
  rcases x with ⟨k,b⟩
  have hp := pairLine4_entry_mul g h k
  have hl := pairLine4_mul g h k
  rw [hl] at hp
  rcases pairLine4_entry h k with hs | hs <;>
    rcases pairLine4_entry g (pairLine4 h k) with ht | ht <;>
    cases b <;> simp [orientedLine4, hl, hp, hs, ht]

private theorem orientedLine4_flip (g : Equiv.Perm (Fin 4)) (k : Fin 3) (b : Bool) :
    orientedLine4 g (k,!b) = ((orientedLine4 g (k,b)).1, !(orientedLine4 g (k,b)).2) := by
  revert g k b
  decide

private theorem pairLine4_neg_flip (g : Equiv.Perm (Fin 4)) (k : Fin 3)
    (h : s4PairMatrix g k k = -1) :
    pairLine4 g k = k ∧ orientedLine4 g (k,true) = (k,false) := by
  revert g k
  decide

private theorem fixedLines_character4 (g : Equiv.Perm (Fin 4)) :
    ((Finset.univ.filter (fun x : Fin 3 × Bool => orientedLine4 g x = x)).card : ℤ) + 1 =
      ((Finset.univ.filter (fun i : Fin 3 => pairLine4 g i = i)).card : ℤ) +
      ((Finset.univ.filter (fun i : Fin 4 => g i = i)).card : ℤ) := by
  revert g
  decide

section Subgroup

variable (G : Subgroup (Equiv.Perm (Fin 4)))

private instance : MulAction G (Fin 3) where
  smul g i := pairLine4 g.val i
  one_smul := pairLine4_one
  mul_smul g h i := pairLine4_mul g.val h.val i

private instance : MulAction G (Fin 3 × Bool) where
  smul g i := orientedLine4 g.val i
  one_smul := orientedLine4_one
  mul_smul g h i := orientedLine4_mul g.val h.val i

private theorem smul_pair_fst (g : G) (x : Fin 3 × Bool) :
    (g • x).1 = g • x.1 := rfl

private theorem signed_flip_exists (hTrans : ∀ i : Fin 4, ∃ g ∈ G, g 0 = i)
    (k : Fin 3) : ∃ g : G, g • k = k ∧ g • (k,true) = (k,false) := by
  obtain ⟨g,hg,_,hs⟩ := exists_neg_one_in_lineStabilizer_of_transitive G hTrans k
  exact ⟨⟨g,hg⟩, pairLine4_neg_flip g k hs⟩

private theorem signed_orbit_eq (hTrans : ∀ i : Fin 4, ∃ g ∈ G, g 0 = i)
    (i : Fin 3) (x : Fin 3 × Bool) :
    x ∈ MulAction.orbit G (i,true) ↔ x.1 ∈ MulAction.orbit G i := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g, congrArg Prod.fst hg⟩
  · rintro ⟨g,hg⟩
    have hg' : (g • (i,true)).1 = x.1 := hg
    by_cases h : (g • (i,true)).2 = x.2
    · exact ⟨g, Prod.ext hg' h⟩
    · obtain ⟨q,_,hq⟩ := signed_flip_exists G hTrans i
      refine ⟨g*q,?_⟩
      change (g * q) • (i,true) = x
      rw [mul_smul, hq]
      have he := orientedLine4_flip g.val i true
      change orientedLine4 g.val (i,false) = x
      rw [show false = !true by rfl, he]
      refine Prod.ext hg' ?_
      cases hx : (g • (i,true)).2 <;> cases hy : x.2 <;> simp_all

private theorem signed_stabilizer_le (i : Fin 3) :
    stabilizer G (i,true) ≤ stabilizer G i := by
  intro g hg
  exact congrArg Prod.fst hg

private theorem signed_stabilizer_relIndex (hTrans : ∀ i : Fin 4, ∃ g ∈ G, g 0 = i)
    (i : Fin 3) : (stabilizer G (i,true)).relIndex (stabilizer G i) = 2 := by
  obtain ⟨q,hqi,hq⟩ := signed_flip_exists G hTrans i
  rw [Subgroup.relIndex]
  apply Subgroup.index_eq_two_iff_exists_notMem_and.mpr
  refine ⟨⟨q,hqi⟩,?_,?_⟩
  · change q • (i,true) ≠ (i,true)
    simp [hq]
  · intro b
    have hb : (b.val • (i,true)).1 = i := b.property
    by_cases h : (b.val • (i,true)).2 = true
    · right
      exact Prod.ext hb h
    · left
      change (b.val * q) • (i,true) = (i,true)
      rw [mul_smul,hq]
      have he := orientedLine4_flip b.val.val i true
      change orientedLine4 b.val.val (i,false) = (i,true)
      rw [show false = !true by rfl, he]
      refine Prod.ext hb ?_
      cases ht : (b.val • (i,true)).2 <;> simp_all

end Subgroup

private theorem fixed_count_from_orbit_reps {G X I : Type*} [Group G] [MulAction G X]
    [Fintype I] [Finite X] [Finite G] (r : I → X)
    (h : ∀ a : X, ∃! i : I, a ∈ MulAction.orbit G (r i)) (g : G) :
    Nat.card {a : X // g • a = a} =
      ∑ i : I, TruthMines.Core.NumberTheory.Arith.CosetFixedPoints.fixed g (stabilizer G (r i)) := by
  classical
  let T (i : I) := {c : G ⧸ stabilizer G (r i) // g • c = c}
  let F : (Σ i : I, T i) → {a : X // g • a = a} := fun ⟨i,c⟩ =>
    ⟨ofQuotientStabilizer G (r i) c.1, by
      rw [← ofQuotientStabilizer_smul, c.2]⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨i,c⟩ ⟨j,d⟩ hcd
      have ha : ofQuotientStabilizer G (r i) c.1 =
          ofQuotientStabilizer G (r j) d.1 := congrArg Subtype.val hcd
      obtain ⟨k,hk,hu⟩ := h (ofQuotientStabilizer G (r i) c.1)
      have hi : i = k := hu i (ofQuotientStabilizer_mem_orbit G (r i) c.1)
      have hj : j = k := hu j (ha.symm ▸ ofQuotientStabilizer_mem_orbit G (r j) d.1)
      obtain rfl : i = j := hi.trans hj.symm
      have hcd' : c = d := Subtype.ext (injective_ofQuotientStabilizer G (r i) ha)
      subst d
      rfl
    · intro a
      obtain ⟨i,⟨q,hq⟩,_⟩ := h a.1
      let c : G ⧸ stabilizer G (r i) := q
      have hc : g • c = c := by
        apply injective_ofQuotientStabilizer G (r i)
        rw [ofQuotientStabilizer_smul]
        change g • (q • r i) = q • r i
        change q • r i = a.1 at hq
        rw [hq, a.2]
      exact ⟨⟨i,⟨c,hc⟩⟩, Subtype.ext hq⟩
  have he := Nat.card_congr (Equiv.ofBijective F hF).symm
  rw [Nat.card_sigma] at he
  exact he

/-- Actual finite Galois-group permutation relation. The index-two
subgroup pairs are not selected by a classification of possible quartic
Galois groups and include the nonnormal quartic case. -/
theorem quartic_permutation_relation (G : Subgroup (Equiv.Perm (Fin 4)))
    (hTrans : ∀ i : Fin 4, ∃ g ∈ G, g 0 = i) :
    ∃ (I : Type) (fI : Fintype I) (H K : I → Subgroup G),
      letI := fI
      (∀ i, K i ≤ H i ∧ (K i).relIndex (H i) = 2) ∧
      ∀ g : G,
        ((Finset.univ.filter (fun i : Fin 4 => g.val i = i)).card : ℤ) +
          ∑ i : I, (TruthMines.Core.NumberTheory.Arith.CosetFixedPoints.fixed g (H i) : ℤ) =
        1 + ∑ i : I, (TruthMines.Core.NumberTheory.Arith.CosetFixedPoints.fixed g (K i) : ℤ) := by
  classical
  let I := MulAction.orbitRel.Quotient G (Fin 3)
  let fI := Fintype.ofFinite I
  let : Fintype I := fI
  let r : I → Fin 3 := Quotient.out
  let H (i : I) := stabilizer G (r i)
  let K (i : I) := stabilizer G (r i,true)
  have hRep (a : Fin 3) : ∃! i : I, a ∈ MulAction.orbit G (r i) := by
    let q : I := Quotient.mk'' a
    have he (i : I) : a ∈ MulAction.orbit G (r i) ↔ q = i := by
      rw [← MulAction.orbitRel.Quotient.orbit_eq_orbit_out i Quotient.out_eq']
      exact MulAction.orbitRel.Quotient.mem_orbit
    exact ⟨q,(he q).mpr rfl,fun i hi => ((he i).mp hi).symm⟩
  have hRepSigned (a : Fin 3 × Bool) :
      ∃! i : I, a ∈ MulAction.orbit G (r i,true) := by
    simpa only [signed_orbit_eq G hTrans] using hRep a.1
  refine ⟨I,fI,H,K,?_,?_⟩
  · exact fun i => ⟨signed_stabilizer_le G (r i), signed_stabilizer_relIndex G hTrans (r i)⟩
  · intro g
    have h1 := fixed_count_from_orbit_reps r hRep g
    have h2 := fixed_count_from_orbit_reps (fun i => (r i,true)) hRepSigned g
    have h3 := fixedLines_character4 g.val
    change _ + ∑ i : I, (TruthMines.Core.NumberTheory.Arith.CosetFixedPoints.fixed g (stabilizer G (r i)) : ℤ) =
      1 + ∑ i : I, (TruthMines.Core.NumberTheory.Arith.CosetFixedPoints.fixed g (stabilizer G (r i,true)) : ℤ)
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← h1, ← h2]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change ((Finset.univ.filter (fun i : Fin 4 => g.val i = i)).card : ℤ) +
      ((Finset.univ.filter (fun i : Fin 3 => pairLine4 g.val i = i)).card : ℤ) =
      1 + ((Finset.univ.filter (fun x : Fin 3 × Bool => orientedLine4 g.val x = x)).card : ℤ)
    omega

end TruthMines.Results.GL4BeyondEndoscopy
