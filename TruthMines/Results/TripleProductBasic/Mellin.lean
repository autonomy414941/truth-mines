/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Profile
public import TruthMines.Results.TripleProductBasic.Reassembly

/-!
# Balancing the complex arguments

Each unit allocated to the ith column shifts the last order and
moves two powers of the ith fiber argument. The common discrepancy
is exactly the square root of the residue cardinality.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open Finset
open scoped Classical

namespace Raw

variable {P : Parameters} {S : ℂ} {r s : Raw} {p : ℤ}

private lemma one_block (P : Parameters) (S : ℂ) (hr : r.Usable) (i : B) :
    P.Y i ^ r.point.κ i * P.Z S i ^ r.point.T i =
      (P.Y i ^ r.1.k i * P.Z S i ^ r.1.l i) *
      (P.Y i ^ r.shift * (P.X / (S * ∏ j, P.Y j)) ^ r.alloc i) := by
  have he : P.Z S i = P.Y i ^ 2 * (P.X / (S * ∏ j, P.Y j)) := by
    unfold Parameters.Z
    ring
  obtain ⟨ht,hκ,_⟩ := r.orders hr i
  have h : P.Y i ^ r.point.κ i * (P.Y i ^ 2) ^ r.alloc i = P.Y i ^ r.1.k i * P.Y i ^ r.shift := by
    rw [← pow_mul,← pow_add,hκ,pow_add]
  rw [ht,pow_add,show P.Z S i ^ r.alloc i =
    (P.Y i ^ 2) ^ r.alloc i * (P.X / (S * ∏ j, P.Y j)) ^ r.alloc i from
      (congrArg (· ^ r.alloc i) he).trans (mul_pow _ _ _),← mul_assoc,← mul_assoc,h]
  ring

private lemma all_blocks (hc : P.cone S) (hs : S ≠ 0) (hr : r.Usable) :
    S ^ r.shift * (∏ i, P.Y i ^ r.point.κ i * P.Z S i ^ r.point.T i) =
      P.X ^ r.shift * ∏ i, P.Y i ^ r.1.k i * P.Z S i ^ r.1.l i := by
  simp_rw [one_block P S hr]
  rw [prod_mul_distrib,prod_mul_distrib (f := fun i => P.Y i ^ r.shift),
    prod_pow,prod_pow_eq_pow_sum]
  have hn : S * (∏ j, P.Y j) ≠ 0 :=
    mul_ne_zero hs (prod_ne_zero_iff.mpr fun i _ => hc.2.1 i)
  have he : S ^ r.shift * ((∏ j, P.Y j) ^ r.shift *
      (P.X / (S * ∏ j, P.Y j)) ^ r.shift) = P.X ^ r.shift := by
    rw [← mul_assoc,← mul_pow,← mul_pow,mul_div_cancel₀ _ hn]
  rw [mul_left_comm,show (∑ i, r.alloc i) = r.shift from rfl,he,mul_comm]

public lemma argument (hc : P.cone S) (hs : S ≠ 0) (hr : r.Usable)
    (hm : r.Match p s) (A : Weights) :
    P.X ^ p * (∏ i, P.Y i ^ r.point.κ i * P.Z S i ^ r.point.T i) *
        (r.modulator A * S ^ r.shift) = P.coefficient S A s := by
  have he : P.X ^ p * P.X ^ r.shift = P.X ^ s.1.n := by
    rw [← zpow_natCast,← zpow_add₀ hc.1,← hm.degree,zpow_natCast]
  have hw : r.2 = s.2 := by
    have hf := congrArg Prod.snd hm.frame
    exact hf
  rw [mul_comm (r.modulator A),← mul_assoc,mul_assoc (P.X ^ _),mul_comm _ (S ^ r.shift),
    all_blocks hc hs hr,← mul_assoc,he]
  simp only [modulator,Parameters.coefficient,Parameters.scalar,frequency,Pi.mul_apply,
    hw,hm.k,hm.l,mul_pow,prod_mul_distrib]
  ring

end Raw

end TruthMines.Results.TripleProductBasic
