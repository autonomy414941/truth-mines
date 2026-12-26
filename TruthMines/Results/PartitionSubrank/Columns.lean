module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Shared.LinearNormalization

/-!
A polynomial matrix with no injective specialization has a polynomial
column relation. One pivot at a time, keeping a prescribed nonempty
principal open set available for specialization.
-/

@[expose] public section

open Finset MvPolynomial
open TruthMines.Core.NumberTheory.Transcendence.Shared.LinearNormalization (exists_base_nonzero)

namespace TruthMines.Results.PartitionSubrank
noncomputable section

variable {J O R V K : Type} [CommRing R] [IsDomain R] [Field K]

private def Free (s : Finset J) (H : J → O → R) : Prop :=
  ∀ c : J → R, (∀ o, ∑ j ∈ s, c j * H j o = 0) → ∀ j ∈ s, c j = 0

private def pivot (H : J → O → R) (a : J) (u : O) (j : J) (o : O) :=
  H a u * H j o - H a o * H j u

omit [IsDomain R] in
private theorem comb (H : J → O → R) (s : Finset J) (a : J) (u o : O) (c : J → R) :
    ∑ j ∈ s, c j * pivot H a u j o =
      H a u * ∑ j ∈ s, c j * H j o - H a o * ∑ j ∈ s, c j * H j u := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by unfold pivot; ring

private theorem reduce [DecidableEq J] {s : Finset J} {a : J} (ha : a ∉ s)
    {H : J → O → R} (h : Free (insert a s) H) :
    ∃ u, H a u ≠ 0 ∧ Free s (pivot H a u) := by
  obtain ⟨u,hu⟩ : ∃ u, H a u ≠ 0 := by
    by_contra! h0
    exact one_ne_zero (show (1 : R) = 0 by
      simpa using h (fun j => if j = a then 1 else 0)
        (fun o => by simp [sum_insert ha,h0,ha]) a (mem_insert_self _ _))
  refine ⟨u,hu,fun c hc j hj => ?_⟩
  let d (i : J) := if i = a then -(∑ k ∈ s, c k * H k u) else H a u * c i
  have hd (i) (hi : i ∈ s) : d i = H a u * c i :=
    ite_eq_right (by rintro rfl; contradiction)
  refine (mul_eq_zero.mp ((hd j hj).symm.trans (h d ?_ j (mem_insert_of_mem hj)))).resolve_left hu
  intro o
  rw [sum_insert ha, sum_congr rfl (fun i hi => congrArg (· * H i o) (hd i hi))]
  simp only [mul_assoc, ← mul_sum]
  have he := hc o
  rw [comb] at he
  rw [show d a = _ from ite_eq_left (rfl : a = a)]
  linear_combination he

private theorem restore [DecidableEq J] {s : Finset J} {a : J} (ha : a ∉ s)
    {H : J → O → R} {u : O} (hu : H a u ≠ 0) (h : Free s (pivot H a u)) :
    Free (insert a s) H := by
  intro c hc
  have hh (o) : ∑ j ∈ s, c j * H j o = -(c a * H a o) := by
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; simpa [sum_insert ha] using hc o)
  have hs := h c (fun o => by rw [comb, hh, hh]; ring)
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · have he := hc u
    rw [sum_insert ha, sum_eq_zero (fun i hi => by rw [hs i hi,zero_mul]), add_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hu
  exact hs j hj

private theorem specialize [Infinite K] (s : Finset J) (H : J → O → MvPolynomial V K)
    (Q : MvPolynomial V K) (hQ : Q ≠ 0) (h : Free s H) :
    ∃ b, eval b Q ≠ 0 ∧ Free s (fun j o => eval b (H j o)) := by
  classical
  induction s using Finset.induction_on generalizing H Q with
  | empty =>
    obtain ⟨b,hb⟩ := exists_base_nonzero K (E := K) hQ
    exact ⟨b,by simpa using hb,by simp [Free]⟩
  | @insert a s ha ih =>
    obtain ⟨u,hu,h'⟩ := reduce ha h
    obtain ⟨b,hb,hb'⟩ := ih _ _ (mul_ne_zero hQ hu) h'
    rw [map_mul, mul_ne_zero_iff] at hb
    exact ⟨b,hb.1,restore ha hb.2 (by unfold pivot; simpa [pivot] using hb')⟩

theorem relation [Infinite K] [Fintype J] (H : J → O → MvPolynomial V K)
    (Q : MvPolynomial V K) (hQ : Q ≠ 0)
    (h : ∀ b, eval b Q ≠ 0 → ¬ LinearIndependent K (fun j o => eval b (H j o))) :
    ∃ (c : J → MvPolynomial V K) (u : J), c u ≠ 0 ∧ ∀ o, ∑ j, c j * H j o = 0 := by
  by_cases hf : Free univ H
  · obtain ⟨b,hbQ,hb⟩ := specialize _ _ Q hQ hf
    apply (h b hbQ ?_).elim
    refine Fintype.linearIndependent_iff.mpr fun c hc j => hb c ?_ j (mem_univ _)
    intro o
    simpa [Finset.sum_apply] using congrFun hc o
  unfold Free at hf
  push Not at hf
  obtain ⟨c,hc,u,_,hu⟩ := hf
  exact ⟨c,u,hu,hc⟩

end
end TruthMines.Results.PartitionSubrank
