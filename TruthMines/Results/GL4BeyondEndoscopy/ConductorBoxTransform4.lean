-- SPDX-License-Identifier: MIT
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # Invertible finite conductor-box transform

The matrix of conditional tail masses at component valuation levels
has entries r^(t-k)_+, with r the inverse residue cardinal. Its inverse
is the finite difference of a one-sided geometric difference, so the
product matrix on all conductor-bounded tuples is injective. -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

def conductorBoxTail4 (r : ℝ) {d : ℕ} (k t : Fin (d+1)) : ℝ :=
  r^(t.val-k.val)

private def boxPrefixRecovery4 (r : ℝ) {d : ℕ} (k x : Fin (d+1)) : ℝ :=
  if h : k.val < d then
    ((if x = k then 1 else 0) - r*(if x = ⟨k.val+1,by omega⟩ then 1 else 0))/(1-r)
  else if x = k then 1 else 0

private theorem boxPrefixRecovery4_mul (r : ℝ) (hr : r ≠ 1) {d : ℕ}
    (k t : Fin (d+1)) :
    ∑ x : Fin (d+1), boxPrefixRecovery4 r k x * conductorBoxTail4 r x t =
      if t.val ≤ k.val then 1 else 0 := by
  by_cases hk : k.val < d
  · let j : Fin (d+1) := ⟨k.val+1,by omega⟩
    have hcoeff (x : Fin (d+1)) : boxPrefixRecovery4 r k x =
        (if x=k then 1 else 0)/(1-r) - r*(if x=j then 1 else 0)/(1-r) := by
      simp only [boxPrefixRecovery4,dite_eq_left hk,j,sub_div]
    simp_rw [hcoeff,sub_mul,Finset.sum_sub_distrib,div_eq_mul_inv,
      mul_assoc]
    have h1 : (∑ x : Fin (d+1), (if x=k then 1 else 0) *
      ((1-r)⁻¹*conductorBoxTail4 r x t)) = (1-r)⁻¹*conductorBoxTail4 r k t := by simp
    have h2 : (∑ x : Fin (d+1), r*((if x=j then 1 else 0) *
      ((1-r)⁻¹*conductorBoxTail4 r x t))) = r*((1-r)⁻¹*conductorBoxTail4 r j t) := by
      rw [← Finset.mul_sum]
      simp
    rw [h1,h2]
    by_cases ht : t.val ≤ k.val
    · have htk : t.val-k.val=0 := Nat.sub_eq_zero_of_le ht
      have htj : t.val-j.val=0 := by dsimp [j]; omega
      simp only [conductorBoxTail4,htk,htj,pow_zero,mul_one,ite_eq_left ht]
      field_simp [sub_ne_zero.mpr hr.symm]
    · have he : t.val-k.val = (t.val-j.val)+1 := by dsimp [j]; omega
      simp only [conductorBoxTail4,he,pow_succ,ite_eq_right ht]
      ring
  · have ht : t.val≤k.val := by omega
    simp [boxPrefixRecovery4,hk,conductorBoxTail4,Nat.sub_eq_zero_of_le ht,ht]

private def boxRecovery4 (r : ℝ) {d : ℕ} (k x : Fin (d+1)) : ℝ :=
  boxPrefixRecovery4 r k x -
    if h : 0 < k.val then boxPrefixRecovery4 r ⟨k.val-1,by omega⟩ x else 0

private theorem boxRecovery4_mul (r : ℝ) (hr : r ≠ 1) {d : ℕ}
    (k t : Fin (d+1)) :
    ∑ x : Fin (d+1), boxRecovery4 r k x * conductorBoxTail4 r x t =
      if t=k then 1 else 0 := by
  by_cases hk : 0 < k.val
  · let j : Fin (d+1) := ⟨k.val-1,by omega⟩
    simp only [boxRecovery4,dite_eq_left hk,sub_mul,Finset.sum_sub_distrib,
      boxPrefixRecovery4_mul r hr]
    by_cases he : t=k
    · subst t
      have hnon : ¬ k.val ≤ k.val-1 := by omega
      simp [hnon]
    · have hn : t.val ≠ k.val := fun h => he (Fin.ext h)
      by_cases ht : t.val≤j.val
      · have ht' : t.val≤k.val := by dsimp [j] at ht; omega
        simp [j,ht,ht',he]
      · have ht' : ¬ t.val≤k.val := by dsimp [j] at ht; omega
        simp [j,ht,ht',he]
  · have hk0 : k.val=0 := by omega
    simp only [boxRecovery4,dite_eq_right hk,sub_zero,boxPrefixRecovery4_mul r hr]
    congr 1
    exact propext ⟨fun h => Fin.ext (by omega),fun h => by rw [h]⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
abbrev ConductorBox4 {ι : Type*} (d : ι → ℕ) := (i : ι) → Fin (d i+1)
local notation "T" => (ConductorBox4 d)

/-- The genuine finite conditional-tail matrix is invertible on the
product of valuation boxes, for arbitrary positive residue degrees. -/
theorem conductorBoxTransform4_injective (r : ι → ℝ) (hr : ∀ i, r i ≠ 1) :
    Function.Injective (fun a : T → ℝ => fun k : T =>
      ∑ t : T, a t * ∏ i : ι, conductorBoxTail4 (r i) (k i) (t i)) := by
  intro a b h
  have hinv (c : T → ℝ) (k : T) :
      (∑ x : T, (∏ i : ι, boxRecovery4 (r i) (k i) (x i)) *
        (∑ t : T, c t * ∏ i : ι, conductorBoxTail4 (r i) (x i) (t i))) = c k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ t : T, if t=k then c t else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        calc
          _ = c t * ∑ x : T, ∏ i : ι,
              boxRecovery4 (r i) (k i) (x i) * conductorBoxTail4 (r i) (x i) (t i) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.prod_mul_distrib]
              ring
          _ = c t * ∏ i : ι, (if t i = k i then 1 else 0) := by
              rw [← Fintype.prod_sum (fun i x =>
                boxRecovery4 (r i) (k i) x * conductorBoxTail4 (r i) x (t i))]
              simp_rw [boxRecovery4_mul (r _) (hr _)]
          _ = if t=k then c t else 0 := by
              by_cases ht : t=k
              · subst t; simp
              · have hex : ∃ i, t i ≠ k i := not_forall.mp (fun hh => ht (funext hh))
                obtain ⟨i,hi⟩ := hex
                rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),mul_zero,ite_eq_right ht]
      _ = c k := by simp
  funext k
  rw [← hinv a k,← hinv b k]
  exact congrArg (fun F : T → ℝ =>
    ∑ x : T, (∏ i : ι, boxRecovery4 (r i) (k i) (x i))*F x) h

end TruthMines.Results.GL4BeyondEndoscopy
