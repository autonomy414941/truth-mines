/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Tables

/-!
# The three simultaneous Weyl actions

Relabel the variables, table entries and staircase shifts at the
same time. The Euler arguments and all seven multiplicities stay
fixed. Only the sign of the permutation is introduced.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

public lemma parity_mul (σ τ : Weyl) : parity (σ * τ) = parity σ * parity τ := by
  simp only [parity,Pi.mul_apply,map_mul,Units.val_mul,Int.cast_mul,Finset.prod_mul_distrib]

public lemma norm_parity (σ : Weyl) : ‖parity σ‖ = 1 := by
  rw [parity,norm_prod]
  apply Finset.prod_eq_one
  intro i _
  rcases Int.units_eq_one_or (Equiv.Perm.sign (σ i)) with h|h <;> simp [h]

public lemma parity_sq (σ : Weyl) : parity σ * parity σ = 1 := by
  rw [parity,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rcases Int.units_eq_one_or (Equiv.Perm.sign (σ i)) with h|h <;> simp [h]

namespace Table

variable (τ : Weyl)

@[expose] public def onCell : Equiv.Perm Cell := Equiv.piCongrRight τ

private def onPair : Equiv.Perm (B × B) where
  toFun p := (p.1,τ p.1 p.2)
  invFun p := (p.1,(τ p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

private def onLetter : Equiv.Perm Letter :=
  (onCell τ).sumCongr ((onPair τ).sumCongr (onPair τ))

public def reindex : Equiv.Perm Table :=
  (onLetter τ).symm.arrowCongr (Equiv.refl ℕ)

variable (t : Table)

public lemma reindex_tri (c : Cell) : (reindex τ t).tri c = t.tri (onCell τ c) := by rfl

public lemma reindex_single (i a : B) : (reindex τ t).single i a = t.single i (τ i a) := by rfl

public lemma reindex_pair (i a : B) : (reindex τ t).pair i a = t.pair i (τ i a) := by rfl

public lemma reindex_n : (reindex τ t).n = t.n :=
  Equiv.sum_comp (onCell τ) t.tri

public lemma reindex_k (i : B) : (reindex τ t).k i = t.k i :=
  Equiv.sum_comp (τ i) (t.single i)

public lemma reindex_l (i : B) : (reindex τ t).l i = t.l i :=
  Equiv.sum_comp (τ i) (t.pair i)

public lemma reindex_margin (i a : B) : (reindex τ t).margin i a = t.margin i (τ i a) := by
  unfold margin
  conv_rhs =>
    rw [← Equiv.sum_comp (onCell τ) (fun c : Cell => if c i = τ i a then t.tri c else 0)]
  simp only [reindex_tri,show ∀ c, onCell τ c i = τ i (c i) from fun _ => rfl,Equiv.apply_eq_iff_eq]

public lemma reindex_wedge (i a : B) : (reindex τ t).wedge i a = t.wedge i (τ i a) := by
  have h := (reindex τ t).wedge_pair i a
  rw [reindex_l,reindex_pair] at h
  exact Nat.add_right_cancel (h.trans (t.wedge_pair i (τ i a)).symm)

public lemma reindex_count (i a : B) : (reindex τ t).count i a = t.count i (τ i a) := by
  rw [count,reindex_margin,reindex_single,reindex_wedge]
  rfl

end Table

namespace Raw

@[expose] public def permute (τ : Weyl) : Equiv.Perm Raw :=
  (Table.reindex τ).prodCongr (Equiv.mulRight τ)

public lemma permute_wt (τ : Weyl) (r : Raw) (i a : B) :
    (permute τ r).wt i a = r.wt i (τ i a) := by
  change (Table.reindex τ r.1).count i a + descentExponents ((r.2 * τ) i a) = _
  rw [Table.reindex_count]
  rfl

end Raw

end TruthMines.Results.TripleProductBasic
