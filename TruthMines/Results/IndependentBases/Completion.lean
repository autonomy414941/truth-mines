module

public import TruthMines.Results.IndependentBases.Leading

/-!
# Increasing the precision of a family of approximants

The outer index j tends to infinity in the ordinary sense. Each
approximant is itself a sequence on the fixed sampling scales n.
A limit here has height O(n), with just one implied constant.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith Cobham PadicDynamics Filter Real Topology
open scoped Classical

variable {K A : Type} [Field K] [NumberField K] [Sampling] [Fintype A]
  {x y : ℕ → K} {u t : ℕ → ℕ → K} {v : Place K} {r : ℝ}

theorem slow_mul (hx : x ∈ slower v (r - rate v y)) (hy : Moderate y) :
    x * y ∈ slower v r := by
  refine ⟨hx.1.mul hy,fun h => ?_⟩
  rw [rate_mul v hx.1 hy h]
  rw [map_mul] at h
  exact lt_sub_iff_add_lt.mp (hx.2 (left_ne_zero_of_mul h))

theorem moderate_sub (hx : Moderate x) (hy : Moderate y) : Moderate (x - y) := by
  have hn : Moderate (-y) := by
    simpa only [← Pi.one_def, ← Pi.neg_def, neg_mul, one_mul] using
      (Moderate.const (-1 : K)).mul hy
  rw [sub_eq_add_neg]
  exact hx.add hn

theorem moderate_inv (hx : Moderate x) : Moderate x⁻¹ := by
  obtain ⟨B,hB,h⟩ := hx
  refine ⟨B,hB,?_⟩
  simpa only [Pi.inv_apply,height_inv] using h

theorem moderate_sum {a : A → ℕ → K} (ha : ∀ i, Moderate (a i)) :
    Moderate (∑ i, a i) := by
  suffices ∀ s : Finset A, Moderate (∑ i ∈ s, a i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Moderate.const 0
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (ha i).add ih

def negligible (v : Place K) (u : ℕ → ℕ → K) :=
  ∀ r : ℝ, ∀ᶠ j in atTop, u j ∈ slower v r

def coherent (v : Place K) (u : ℕ → ℕ → K) :=
  ∀ r : ℝ, ∀ᶠ j in atTop, ∀ᶠ k in atTop, u j - u k ∈ slower v r

def stabilizes (v : Place K) (u : ℕ → ℕ → K) :=
  ∃ x, Moderate x ∧ negligible v (fun j => u j - x)

theorem coherent.mul (h : coherent v u) (hx : Moderate x) :
    coherent v (fun j => u j * x) := by
  intro r
  filter_upwards [h (r - rate v x)] with j hj
  filter_upwards [hj] with k hk
  rw [← sub_mul]
  exact slow_mul hk hx

theorem negligible.mul (h : negligible v u) (hx : Moderate x) :
    negligible v (fun j => u j * x) :=
  fun r => (h (r - rate v x)).mono fun _ hj => slow_mul hj hx

theorem coherent.congr (h : coherent v u) (hm : ∀ j, Moderate (t j))
    (he : ∀ j, atScale (u j) = atScale (t j)) : coherent v t := by
  intro r
  filter_upwards [h r] with j hj
  filter_upwards [hj] with k hk
  exact slow_congr hk (moderate_sub (hm j) (hm k))
    (by rw [map_sub,map_sub,he,he])

theorem negligible.congr (h : negligible v u) (hm : ∀ j, Moderate (t j))
    (he : ∀ j, atScale (u j) = atScale (t j)) : negligible v t :=
  fun r => (h r).mono fun j hj => slow_congr hj (hm j) (he j)

theorem from_product (hm : ∀ j, Moderate (u j)) (hx : Moderate x) (hn : atScale x ≠ 0)
    (he : ∀ j, atScale (u j * x) = atScale (t j))
    (h : negligible v t) : negligible v u := by
  refine (h.mul (moderate_inv hx)).congr hm (fun j => ?_)
  rw [map_mul, ← he j, ← map_mul]
  apply atScale_eq.mpr
  filter_upwards [ne_along hn] with n hn'
  simp only [Pi.mul_apply, Pi.inv_apply, mul_inv_cancel_right₀ hn']

theorem stabilizes.from_product (hm : ∀ j, Moderate (u j)) (hx : Moderate x)
    (hn : atScale x ≠ 0) (he : ∀ j, atScale (u j * x) = atScale (t j))
    (h : stabilizes v t) : stabilizes v u := by
  obtain ⟨y,hy,h⟩ := h
  refine ⟨y * x⁻¹,hy.mul (moderate_inv hx), IndependentBases.from_product
    (fun j => ?_) hx hn ?_ h⟩
  · exact moderate_sub (hm j) (hy.mul (moderate_inv hx))
  · intro j
    rw [sub_mul, map_sub, he j, map_sub]
    congr 1
    apply atScale_eq.mpr
    filter_upwards [ne_along hn] with n hn'
    simp only [Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_right₀ hn']

theorem stabilizes.sum {a : A → ℕ → K} (ha : ∀ i, Moderate (a i))
    {c : ℕ → A → ℕ → K} (hc : ∀ i, stabilizes v (fun j => c j i)) :
    stabilizes v (fun j => ∑ i, a i * c j i) := by
  choose z hz he using hc
  refine ⟨_, moderate_sum (fun i => (ha i).mul (hz i)), fun r => ?_⟩
  filter_upwards [eventually_all.mpr (fun i => (he i).mul (ha i) r)] with j hj
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [← mul_sub,mul_comm]
  exact hj i

end TruthMines.IndependentBases
