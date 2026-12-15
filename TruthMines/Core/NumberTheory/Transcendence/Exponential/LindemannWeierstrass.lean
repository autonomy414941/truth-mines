-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba), Transcendence/Exponential/ME/Lindemann.
-- Specialized Galois symmetrization to exact relations, with a direct factorial limit.
module

public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Hermite
import TruthMines.Core.NumberTheory.Arith.AlgHeight.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Algebra.Order.Monoid.Prod

/-! # Linear independence of exponentials of distinct algebraic numbers -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Exponential.Hermite

open Finset Filter

variable {I : Type} [Fintype I] {K : ℕ}

def node (g : Fin K → GQ) (a : I → qbar) (j : Fin K → I) : qbar :=
  ∑ l, g l (a (j l))

def weight (g : Fin K → GQ) (c : I → qbar) (j : Fin K → I) : qbar :=
  ∏ l, g l (c (j l))

def form (a c : I → qbar) (σ : GQ) : ℂ :=
  ∑ i, (σ (c i) : ℂ) * Complex.exp (σ (a i))

lemma expand (g : Fin K → GQ) (a c : I → qbar) (σ : GQ) :
    form (node g a) (weight g c) σ = ∏ l, form a c (σ * g l) := by
  unfold form
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [weight, node, map_prod, map_sum, IntermediateField.coe_sum,
    IntermediateField.coe_prod, Complex.exp_sum, prod_mul_distrib]
  rfl

lemma unique (g : Fin K → GQ) {a c : I → qbar} (ha : Function.Injective a)
    (hc : ∃ i, c i ≠ 0) :
    ∃ j, weight g c j ≠ 0 ∧
      ∀ k, weight g c k ≠ 0 → node g a k = node g a j → k = j := by
  classical
  let S := univ.filter fun i => c i ≠ 0
  have hs : S.Nonempty := by simpa [S, Finset.Nonempty]
  have wt j : weight g c j ≠ 0 ↔ ∀ l, j l ∈ S := by
    simp [weight, prod_ne_zero_iff, S]
  let f : qbar →+ Lex (ℝ × ℝ) :=
    { toFun := fun z => toLex ((z:ℂ).re, (z:ℂ).im)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Complex.ext (congrArg (Prod.fst ∘ ofLex) h)
      (congrArg (Prod.snd ∘ ofLex) h))
  choose j hj best using fun l => exists_max_image S (fun i => f (g l (a i))) hs
  refine ⟨j, (wt j).mpr hj, fun k hk e => ?_⟩
  replace e := congrArg f e
  rw [node, node, map_sum, map_sum, sum_eq_sum_iff_of_le
    (fun l _ => best l _ ((wt k).mp hk l))] at e
  exact funext fun l => ha ((g l).injective (inj (e l (mem_univ _))))

private lemma small_zero (j D : ℕ) (R T : ℝ) :
    ∃ L, Small j D L R T 0 := by
  let c := (D * (2 * R)) ^ (j + 1)
  let a := j * (T * (Real.exp R * R * (Real.exp R * c)))
  have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop c).const_mul a
  rw [mul_zero] at ht
  obtain ⟨L, hL⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  rw [← mul_div_assoc, div_lt_one (by positivity)] at hL
  refine ⟨L, ?_⟩
  simp only [Small, cost, zero_mul, zero_add, pow_mul, pow_succ]
  convert hL using 1
  unfold a c
  ring

private lemma uniform_bound (x : I → qbar) : ∃ B : ℝ, 1 ≤ B ∧ ∀ i, ∀ σ : GQ, ‖σ (x i)‖ ≤ B := by
  obtain ⟨C, hC⟩ := ((Set.finite_iUnion (fun i => Shared.finite_galois_range (x i))).image
    (fun z : qbar => ‖z‖)).bddAbove
  exact ⟨max C 1, le_max_right .., fun i σ => le_max_of_le_left
    (hC ⟨_, Set.mem_iUnion.mpr ⟨i, Set.mem_range_self σ⟩, rfl⟩)⟩

private lemma integral_nonzero {a c : I → qbar}
    (hi : ∀ i, IsIntegral ℤ (c i)) (hu : ∃ j, c j ≠ 0 ∧ ∀ k, c k ≠ 0 → a k = a j → k = j) :
    ∃ σ, form a c σ ≠ 0 := by
  obtain ⟨D, hd, _, hd'⟩ := Arith.exists_nat_denom (Set.finite_range a)
  obtain ⟨R, hr, ha⟩ := uniform_bound a
  obtain ⟨T, _, hc⟩ := uniform_bound c
  obtain ⟨L, hl⟩ := small_zero (Fintype.card I) D R T
  by_contra! h
  exact absurd_small hr hd hl a c hu hd' hi (fun σ j => ha j σ) (fun σ j => hc j σ)
    (fun σ => by change ‖form a c σ‖ ≤ 0; rw [h, norm_zero])

/-- Lindemann–Weierstrass for a finite family of distinct frequencies. -/
theorem independent {a : I → qbar} (ha : Function.Injective a) :
    LinearIndependent qbar (fun i => Complex.exp (a i)) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c he i => ?_
  by_contra hi
  obtain ⟨m, hm, _, hint⟩ := Arith.exists_nat_denom (Set.finite_range c)
  let b : I → qbar := fun j => m * c j
  obtain ⟨g, hg⟩ := Shared.exists_galois_list (Sum.elim a b) _ le_rfl
  have hn : ∃ j, b j ≠ 0 := ⟨i, mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hi⟩
  obtain ⟨σ, hs⟩ := integral_nonzero (c := weight g b) (fun j => IsIntegral.prod _ fun l _ =>
    (hint (j l)).map (g l)) (unique g ha hn)
  obtain ⟨l, hl⟩ := hg σ.symm
  have fix j : (σ * g l) (Sum.elim a b j) = Sum.elim a b j :=
    (congrArg σ (hl j).symm).trans (σ.apply_symm_apply _)
  have fixa j : (σ * g l) (a j) = a j := fix (.inl j)
  have fixb j : (σ * g l) (b j) = b j := fix (.inr j)
  apply hs
  rw [expand]
  apply Finset.prod_eq_zero (mem_univ l)
  simp only [form, fixa, fixb, b, IntermediateField.coe_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ he

end TruthMines.Core.NumberTheory.Transcendence.Exponential.Hermite
