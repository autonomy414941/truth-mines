/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Profile

/-!
# Local finiteness with a polynomial bound

At fixed integral orders each table entry is at most the total
order of the column and tensor variables.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open Finset
open scoped Classical

public lemma entry_limit {r : Raw} (h : r.anchor) (a : Letter) :
    r.1 a ≤ r.point.mass := by
  have hm := r.mass h.1
  rcases a with c | (⟨i,b⟩ | ⟨i,b⟩)
  · exact le_trans (single_le_sum_of_canonicallyOrdered (f := r.1.tri) (mem_univ c))
      (r.anchor_bound h)
  · have hs : r.1.single i b ≤ r.1.k i :=
      single_le_sum_of_canonicallyOrdered (f := r.1.single i) (mem_univ b)
    exact (hs.trans (le_size r.1.k i)).trans (by omega)
  · have hs : r.1.pair i b ≤ r.1.l i :=
      single_le_sum_of_canonicallyOrdered (f := r.1.pair i) (mem_univ b)
    exact (hs.trans (le_size r.1.l i)).trans (by omega)

variable (x : Base)

private def encode (a : {a : Atom // a.val.point = x}) :
    (Letter → Fin (x.mass + 1)) × Weyl :=
  (fun b => ⟨a.val.val.1 b,Nat.lt_succ_of_le
      ((entry_limit a.val.property b).trans_eq (congrArg Base.mass a.property))⟩,
    a.val.val.2)

private lemma encode_injective : Function.Injective (encode x) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact congrArg (fun z => (z.1 i).val) h
  · have hs := congrArg Prod.snd h
    exact hs

public lemma finite_fiber : {a : Atom | a.val.point = x}.Finite :=
  Set.finite_coe_iff.mp (Finite.of_injective _ (encode_injective x))

@[expose] public def pool := (finite_fiber x).toFinset

public lemma mem_pool (a : Atom) : a ∈ pool x ↔ a.val.point = x :=
  Set.Finite.mem_toFinset _

public lemma pool_card : (pool x).card ≤ 216 * (1 + x.mass) ^ 45 := by
  let f : ↥(pool x) → {a : Atom // a.val.point = x} :=
    fun a => ⟨a.val,(mem_pool x a.val).mp a.property⟩
  have hi : Function.Injective f := by
    intro a b h
    have hs := congrArg Subtype.val h
    exact Subtype.ext hs
  have hh := Fintype.card_le_of_injective _ ((encode_injective x).comp hi)
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at hh
  have hc : Fintype.card Letter = 45 := by
    simp [Letter,Cell,B]
  have hw : Fintype.card Weyl = 216 := by
    simp [Weyl,B,Fintype.card_perm,Nat.factorial]
  rwa [hc,hw,mul_comm,add_comm x.mass] at hh

@[expose] public def basic (A : Weights) : Section v :=
  fun t w y d => ∑ a ∈ pool t, a.val.profile v A w y d

end TruthMines.Results.TripleProductBasic
