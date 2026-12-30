module

public import TruthMines.Results.PairedPartitions.Generation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.PairedPartitions

open Finset
open scoped BigOperators Classical

variable {K : Type} [Field K] [Algebra P K] {l r x : K}

lemma origin (x : K) (i : Fin 3) (c : P) : label x i c 0 = 0 := by
  fin_cases i <;> simp [label, shear]

lemma label_zero_iff (x : K) (i : Fin 3) (c : P) (v : Triple K) :
    label x i c v = 0 ↔ v = 0 := by
  conv_lhs => rw [← origin x i c]
  exact ((dir x i).perm c).injective.eq_iff

def inside (x : K) (H : Subalgebra P K) (v : Triple K) : Prop :=
  v.1 ∈ H ∧ x * v.2.1 ∈ H ∧ x^2 * v.2.2 ∈ H

lemma inside_move {H : Subalgebra P K} (hx : x^3 ∈ H)
    (i : Fin 3) (c : P) {v : Triple K} (h : inside x H v) :
    inside x H (label x i c v) := by
  obtain ⟨h₀,h₁,h₂⟩ := h
  have hc := H.algebraMap_mem c
  fin_cases i <;> norm_num [inside, label, shear]
  · rw [mul_assoc]
    exact ⟨H.add_mem h₀ (H.mul_mem hc h₁), h₁, h₂⟩
  · rw [show x * (v.2.1 + algebraMap P K c * x * v.2.2) =
      x*v.2.1 + algebraMap P K c * (x^2 * v.2.2) by ring]
    exact ⟨h₀, H.add_mem h₁ (H.mul_mem hc h₂), h₂⟩
  · rw [show x^2 * (v.2.2 + algebraMap P K c * x * v.1) =
      x^2*v.2.2 + algebraMap P K c * (x^3 * v.1) by ring]
    exact ⟨h₀, h₁, H.add_mem h₂ (H.mul_mem hc (H.mul_mem hx h₀))⟩

lemma inside_iff {H : Subalgebra P K} (hx : x^3 ∈ H)
    (i : Fin 3) (c : P) (v : Triple K) :
    inside x H (label x i c v) ↔ inside x H v := by
  refine ⟨fun h => ?_, inside_move hx i c⟩
  have he := inside_move hx i (-c) h
  change inside x H ((dir x i).act (-c) ((dir x i).act c v)) at he
  rwa [Cycle.add, neg_add_cancel, Cycle.zero] at he

variable [Fintype K]

lemma gap.vanish (h : gap l r) (f : Triple K → ℝ) (hf : centered f)
    (hc : ∀ i c v, f (label (r-l) i c v) = f v) : f = 0 := by
  have he (i) : (dir (r-l) i).av f = f := (dir (r-l) i).av_fixed (hc i)
  have hi := h f f hf hf
  rw [correlation, he, he, he] at hi
  have hh : ∑ v, f v ^ 2 = ip f f := by simp [sq, ip]
  rw [hh] at hi
  apply ip_vanish
  linarith only [hi, le_abs_self (5 * (ip f f + ip f f + ip f f)), ip_nonneg f]


lemma gap.connected (h : gap l r) (S : Triple K → Prop)
    (hc : ∀ i c v, S (label (r-l) i c v) ↔ S v)
    (a b : Triple K) (ha : a ≠ 0) (hb : b ≠ 0) (hs : S a) : S b := by
  by_contra hn
  let p : Triple K → ℝ := fun v => if v = 0 then 0 else 1
  let q : Triple K → ℝ := fun v => if S v then p v else 0
  let f := fun v => (∑ u, p u) * q v - (∑ u, q u) * p v
  have hf : centered f := by
    constructor
    · simp [f, q, p]
    · simp only [f, sum_sub_distrib, ← mul_sum]
      ring
  have he := h.vanish f hf (by intro i c v; simp only [f, q, p, hc, label_zero_iff])
  have e₁ := congrFun he a
  have e₂ := congrFun he b
  simp only [f, q, p, hs, hn, ha, hb, ite_true, ite_false, Pi.zero_apply, mul_one,
    mul_zero] at e₁ e₂
  have hp : 0 < ∑ v, p v := by
    refine sum_pos' (fun v _ => ?_) ⟨a, mem_univ _, by simp [p, ha]⟩
    unfold p
    split <;> norm_num
  unfold p at hp
  linarith only [hp, e₁, e₂]

lemma gap.distinct (h : gap l r) : r ≠ l := by
  rintro rfl
  have hi := h.connected (fun v => v.1 = 0) (by
    intro i c v
    simp [label, shear_zero]) (0,1,0) (1,0,0) (by simp) (by simp) rfl
  exact one_ne_zero hi

lemma gap.field (h : gap l r) : Algebra.adjoin P ({(r-l)^3} : Set K) = ⊤ := by
  let H := Algebra.adjoin P ({(r-l)^3} : Set K)
  have hc : (r-l)^3 ∈ H := Algebra.subset_adjoin (Set.mem_singleton _)
  apply top_unique
  intro z _
  by_cases hz : z = 0
  · subst z
    exact H.zero_mem
  have hs : inside (r-l) H (1,0,0) := by simp [inside]
  exact (h.connected (inside (r-l) H) (inside_iff hc) (1,0,0) (z,0,0)
    (by simp) (by simp [hz]) hs).1

lemma criterion_bound : Claim.criterion := by
  intro F _ _ _ l r
  exact ⟨fun h => ⟨h.distinct, h.field⟩, fun h => positive_gap h.1 h.2⟩

end TruthMines.Results.PairedPartitions
