/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Transcendence.Torsion.ZHat
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Integration of discrete torsion-valued functions on the profinite integers

The translation difference on locally constant functions is surjective
for arbitrary elementwise torsion coefficients. One finite residue period
suffices for a function; extend it by the order of its period sum and use
the negative partial sums. No uniform torsion exponent is required.
-/

@[expose] public noncomputable section

open scoped BigOperators Topology
open Filter TruthMines.Core.NumberTheory.Transcendence

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

/-- Every locally constant function on the genuine profinite integers
factors through a single finite residue quotient. -/
theorem zhatLocallyConstant_period {V : Type} (f : ZHat → V) (hf : IsLocallyConstant f) :
    ∃ m : ℕ+, ∀ x y : ZHat, ZHat.mod m x = ZHat.mod m y → f x = f y := by
  classical
  have h (x : ZHat) : ∃ m : ℕ+, ∀ y : ZHat,
      ZHat.mod m y = ZHat.mod m x → f y = f x := by
    have hn : {y | f y = f x} ∈ 𝓝 x := hf.eventually_eq x
    obtain ⟨m,_,hm⟩ := (ZHat.hasBasis_mod x).mem_iff.mp hn
    exact ⟨m,fun y hy => hm hy⟩
  choose m hm using h
  let U : ZHat → Set ZHat := fun x => {y | ZHat.mod (m x) y = ZHat.mod (m x) x}
  have hU (x : ZHat) : IsOpen (U x) := by
    change IsOpen ((ZHat.mod (m x)) ⁻¹' {ZHat.mod (m x) x})
    exact (ZHat.continuous_mod (m x)).isOpen_preimage _ (isOpen_discrete _)
  have hcover : (Set.univ : Set ZHat) ⊆ ⋃ x, U x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,rfl⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let N := ∏ x ∈ s, (m x).val
  have hN : 0 < N := Finset.prod_pos fun x _ => (m x).prop
  let M : ℕ+ := ⟨N,hN⟩
  refine ⟨M,fun x y hxy => ?_⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨his,hxi⟩ := Set.mem_iUnion.mp hi
  have hdiv : (m i).val ∣ M.val := Finset.dvd_prod_of_mem (fun j => (m j).val) his
  have hxy' := ZHat.mod_eq_of_dvd hdiv hxy
  exact (hm i x hxi).trans (hm i y (hxy'.symm.trans hxi)).symm

variable {V : Type} [AddCommGroup V]

/-- A locally constant torsion-valued function has a locally constant
primitive for the negative forward translation difference. -/
theorem zhatDifference_surjective (f : ZHat → V) (hf : IsLocallyConstant f)
    (ht : ∀ a : V, ∃ e : ℕ, 0 < e ∧ e • a = 0) :
    ∃ g : ZHat → V, IsLocallyConstant g ∧ ∀ x : ZHat, g x - g (x+1) = f x := by
  obtain ⟨m,hm⟩ := zhatLocallyConstant_period f hf
  let S := ∑ i ∈ Finset.range m.val, f (i : ZHat)
  obtain ⟨e,he,heS⟩ := ht S
  let M : ℕ+ := ⟨m.val*e, Nat.mul_pos m.prop he⟩
  have hdiv : m.val ∣ M.val := dvd_mul_right _ _
  have hperiod (i j : ℕ) : f ((i+m.val*j : ℕ) : ZHat) = f (i : ZHat) := by
    apply hm
    simp
  have hsum (j : ℕ) : ∑ i ∈ Finset.range (m.val*j), f (i : ZHat) = j • S := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,Finset.sum_range_add,ih,succ_nsmul]
      suffices h : ∑ i ∈ Finset.range m.val, f ((m.val*j+i : ℕ) : ZHat) = S by
        rw [h]
      apply Finset.sum_congr rfl
      intro i _
      rw [add_comm]
      exact hperiod i j
  have htotal : ∑ i ∈ Finset.range M.val, f (i : ZHat) = 0 :=
    (hsum e).trans heS
  let g : ZHat → V := fun x => -∑ i ∈ Finset.range (ZHat.mod M x).val, f (i : ZHat)
  refine ⟨g,((IsLocallyConstant.iff_continuous _).mpr (ZHat.continuous_mod M)).comp
    (fun z : ZMod M => -∑ i ∈ Finset.range z.val, f (i : ZHat)),?_⟩
  intro x
  let r := (ZHat.mod M x).val
  have hr : r < M.val := ZMod.val_lt _
  have hfact : f x = f (r : ZHat) := by
    apply hm
    apply ZHat.mod_eq_of_dvd hdiv
    simp [r]
  have hnext : (ZHat.mod M (x+1)).val = (r+1) % M.val := by
    rw [map_add,map_one, ← ZMod.natCast_zmod_val (ZHat.mod M x), ← Nat.cast_succ, ZMod.val_natCast]
  change -(∑ i ∈ Finset.range r, f (i : ZHat)) -
    -(∑ i ∈ Finset.range (ZHat.mod M (x+1)).val, f (i : ZHat)) = f x
  rw [hnext,hfact]
  by_cases hx : r+1 < M.val
  · rw [Nat.mod_eq_of_lt hx,Finset.sum_range_succ]
    abel
  · have hEq : r+1 = M.val := by omega
    rw [hEq,Nat.mod_self,Finset.sum_range_zero,neg_zero,sub_zero]
    rw [← hEq,Finset.sum_range_succ] at htotal
    exact neg_eq_of_add_eq_zero_left (by simpa only [add_comm] using htotal)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
