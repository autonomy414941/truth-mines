-- SPDX-License-Identifier: Apache-2.0
-- The cardinality cancellation in almost_field adapts the binary proof
-- by Guillaume Baud and the Left to Solve contributors. See
-- TruthMines/Results/HypercubePartitions/Templates.lean and LICENSE-APACHE.
module

public import TruthMines.Results.QaryPartitions.Heads
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The cost of the additive construction before repair

Convert the effective binary length into a physical length by dividing
by the number of directions. The added r positions compensate for all
rounding in the lower bound on the number of distinct supports.
-/

public section

namespace TruthMines.Results.QaryPartitions

open TruthMines.Results.HypercubePartitions

open Finset Green40Record.RFSpread
open scoped Classical
noncomputable section

variable {n r b d q : ℕ}

private theorem choose_length (hr : 1 ≤ r) (hn : 1 ≤ n) (hb : 1 ≤ b) (hq : 1 ≤ q) (L : ℕ) :
    ∃ h d : ℕ, L ≤ d ∧ 0 < d ∧ (2*n+1)*(q*2^h) ≤ 2*n*(d.choose r*b^r) ∧
      (n*(d*b))^r ≤ (n+2)^r*(r.factorial*(q*2^h)) ∧ d.choose r*b^r ≤ 3^r*(q*2^h) := by
  obtain ⟨h,D,long,_,lo,price,_⟩ :=
    size_data hr (show 1 ≤ 2*n by omega) hq ((L+2*n*r)*b)
  let d := D/b+r
  have large : L + 2*n*r ≤ D/b := (Nat.le_div_iff_mul_le hb).mpr long
  have big : L ≤ d := by unfold d; omega
  have dp : 0 < d := by unfold d; omega
  have lower : D.choose r ≤ d.choose r*b^r := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos r)
    rw [←mul_assoc, ←Nat.descFactorial_eq_factorial_mul_choose,
      ←Nat.descFactorial_eq_factorial_mul_choose]
    have room : D ≤ (d+1-r)*b := by
      rw [show d+1-r = D/b+1 by unfold d; omega, mul_comm]
      exact (Nat.lt_mul_div_succ _ hb).le
    apply (Nat.descFactorial_le_pow _ _).trans
    apply (Nat.pow_le_pow_left room r).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_sub_le_descFactorial d r)
  have bound : 2*n*(d*b) ≤ (2*n+1)*D := by
    unfold d
    have le : 2*n*(r*b) ≤ D := by
      rw [←mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans long
    rw [add_mul, mul_add, add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.div_mul_le_self D b)) le
  have cost : (n*(d*b))^r ≤ (n+2)^r*(r.factorial*(q*2^h)) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (4*n)^r by positivity)
    calc
      _ = (2*n)^r*(2*n*(d*b))^r := by rw [←mul_pow,←mul_pow]; ring
      _ ≤ (2*n)^r*((2*n+1)*D)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound r)
      _ = (2*n+1)^r*(2*n*D)^r := by rw [← mul_pow, ← mul_pow]; ring
      _ ≤ (2*n+1)^r*((2*n+2)^r*(r.factorial*(q*2^h))) := Nat.mul_le_mul_left _ price
      _ ≤ _ := by
        rw [←mul_assoc,←mul_pow,←mul_assoc ((4*n)^r),←mul_pow]
        exact Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (show (2*n+1)*(2*n+2) ≤ 4*n*(n+2) by nlinarith) r)
  refine ⟨h,d,big,dp,?_,cost,?_⟩
  · exact lo.trans (Nat.mul_le_mul_left _ lower)
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < n^r*r.factorial by positivity)
    have hdesc := Nat.descFactorial_le_pow d r
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    calc
      _ = n^r*((r.factorial*d.choose r)*b^r) := by ring
      _ ≤ n^r*(d^r*b^r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdesc)
      _ = (n*(d*b))^r := by simp only [mul_pow]
      _ ≤ (3*n)^r*(r.factorial*(q*2^h)) := cost.trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r))
      _ = _ := by rw [mul_pow]; ring

variable (B : Type) [AddCommGroup B] [Module (ZMod 2) B] [Fintype B] [Nontrivial B]

omit [Nontrivial B] in
private theorem almost_field (K Y : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K]
    [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
    (hr : 1 ≤ r) (hn : 1 ≤ n) (hd : 0 < d)
    (large : r ≤ Fintype.card K) (big : 3*(2*n)+1 ≤ Fintype.card K)
    (field : 2*(2*n)^3*3^r ≤ Fintype.card K)
    (long : 4*(2*n)^2*(3^r)^2*r^2*Fintype.card K ≤ d)
    (lo : (2*n+1)*(Fintype.card K*Fintype.card Y) ≤ 2*n*(d.choose r*(Fintype.card B-1)^r))
    (price : (n*(d*(Fintype.card B-1)))^r ≤
      (n+2)^r*(r.factorial*(Fintype.card K*Fintype.card Y)))
    (lim : d.choose r*(Fintype.card B-1)^r ≤ 3^r*(Fintype.card K*Fintype.card Y)) :
    ∃ (I : Type) (_ : Fintype I) (H : Type) (_ : AddCommGroup H)
      (_ : Module (ZMod 2) H) (_ : Fintype H) (w : I → B →+ H),
      n*(reachable w r)ᶜ.card ≤ Fintype.card H ∧
      Fintype.card H ≤ (Fintype.card I*(Fintype.card B-1))^r ∧
      (n*(Fintype.card I*(Fintype.card B-1)))^r ≤ (n+2)^r*(r.factorial*Fintype.card H) := by
  obtain ⟨w,good⟩ := Row.place B K Y hr (by omega) hd large big field long lo lim
  have small := (gain_le (by omega : 1 ≤ 2*n) lo).1.trans
    (Nat.mul_le_mul_right _ (Nat.choose_le_pow d r))
  have split : Fintype.card (Y × Ambient K Y r) =
      Fintype.card K*Fintype.card Y*(Fintype.card K^(2*Fintype.card Y))^r := by
    rw [Fintype.card_prod,card_ambient K Y hr,←pow_mul,mul_comm (2*Fintype.card Y) r,
      pow_succ];ring
  have cols : Fintype.card (Fin d × (Fin (2*Fintype.card Y) → K)) =
      d*Fintype.card K^(2*Fintype.card Y) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin]
  refine ⟨Fin d × (Fin (2*Fintype.card Y) → K),inferInstance,Y × Ambient K Y r,
    inferInstance,inferInstance,inferInstance,w,?_,?_,?_⟩
  · rw [mul_assoc] at good
    convert! Nat.le_of_mul_le_mul_left good (by decide : 0 < (2:ℕ)) using 5
    congr 2
    apply Subsingleton.elim
  · rw [split,cols,mul_right_comm d,mul_pow (d*_)]
    rw [mul_pow d]
    exact Nat.mul_le_mul_right _ small
  · rw [split,cols,mul_right_comm d,←mul_assoc n,mul_pow (n*_)]
    exact (Nat.mul_le_mul_right _ price).trans_eq (by ring)

theorem almost (hr : 1 ≤ r) (hn : 1 ≤ n) :
    ∃ (I : Type) (_ : Fintype I) (H : Type) (_ : AddCommGroup H)
      (_ : Module (ZMod 2) H) (_ : Fintype H) (w : I → B →+ H),
      n*(reachable w r)ᶜ.card ≤ Fintype.card H ∧
      Fintype.card H ≤ (Fintype.card I*(Fintype.card B-1))^r ∧
      (n*(Fintype.card I*(Fintype.card B-1)))^r ≤ (n+2)^r*(r.factorial*Fintype.card H) := by
  obtain ⟨a,apos,large,field,big⟩ := choose_field r (2*n)
  have card : 1 < Fintype.card B := Fintype.one_lt_card
  obtain ⟨h,d,long,dp,lo,price,lim⟩ :=
    choose_length hr hn (by omega : 1 ≤ Fintype.card B-1) (by positivity : 0 < (2:ℕ)^a)
      (4*(2*n)^2*(3^r)^2*r^2*2^a)
  let Y := Fin h → ZMod 2
  let K := GaloisField 2 a
  let _ : Fintype K := Fintype.ofFinite K
  have size : Fintype.card Y = 2^h := by simp [Y,ZMod.card]
  have order : Fintype.card K = 2^a := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 a apos
  exact almost_field B K Y hr hn dp (large.trans order.ge)
    (big.trans order.ge) (field.trans order.ge) (by rw [order];exact long)
    (by rw [order,size];exact lo) (by rw [order,size];exact price) (by rw [order,size];exact lim)

end
end TruthMines.Results.QaryPartitions
