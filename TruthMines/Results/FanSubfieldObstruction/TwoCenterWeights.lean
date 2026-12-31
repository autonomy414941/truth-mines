module

public import TruthMines.Results.FanSubfieldObstruction.Char3MatchingCollapse

/-!
# Transport of five-set weights through two projections

A product of two determinant entries acquires one nonzero scalar per projection.
The sign from reordering the row disappears because its exponent is even.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction

open Finset TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

/-- Original labels of the remaining points after successive projections. -/
def twoCenterEmbedding (x : Fin 11) (z : Fin 10) : Fin 9 ↪o Fin 11 :=
  z.succAboveOrderEmb.trans x.succAboveOrderEmb

/-- Both projection centers in the original labels. -/
def centerPair (x : Fin 11) (z : Fin 10) : Finset (Fin 11) :=
  {x, x.succAbove z}

theorem exists_centerPair {P : Finset (Fin 11)} (hP : P.card = 2) :
    ∃ x z, centerPair x z = P := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP
  obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hxy.symm
  exact ⟨x, z, rfl⟩

theorem exists_map_twoCenterEmbedding (x : Fin 11) (z : Fin 10) {A : Finset (Fin 11)}
    (h : Disjoint (centerPair x z) A) :
    ∃ A' : Finset (Fin 9), A'.map (twoCenterEmbedding x z).toEmbedding = A := by
  let e := (twoCenterEmbedding x z).toEmbedding
  refine ⟨A.preimage e e.injective.injOn, ?_⟩
  ext a
  constructor
  · rintro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_preimage.mp hb
  · intro ha
    have hax : a ≠ x := fun eq => (Finset.disjoint_left.mp h (by simp [centerPair, eq])) ha
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hax
    have hbz : b ≠ z := fun eq =>
      (Finset.disjoint_left.mp h (by simp [centerPair, eq])) ha
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hbz
    exact Finset.mem_map.mpr ⟨c, Finset.mem_preimage.mpr ha, rfl⟩

/-- The restriction of an even-degree row function to rows through the two centers. -/
def twoCenterKernel (x : Fin 11) (z : Fin 10) (y : Finset (Fin 11) → K)
    (T : Finset (Fin 9)) : K :=
  y (centerPair x z ∪ T.map (twoCenterEmbedding x z).toEmbedding)

private theorem sign_square (n : ℕ) : ((-1 : K) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem twoCenter_union_map (x : Fin 11) (z : Fin 10) (T : Finset (Fin 9)) :
    centerPair x z ∪ T.map (twoCenterEmbedding x z).toEmbedding =
      insert x ((insert z (T.map z.succAboveOrderEmb.toEmbedding)).map
        x.succAboveOrderEmb.toEmbedding) := by
  simp [centerPair, twoCenterEmbedding, Finset.map_insert, Finset.map_map]
  rfl

/-- The same explicit projected row function satisfies the Chowdhury and Fan systems. -/
theorem twoCenterKernel_mem [CharP K 3] {v : Fin 11 → Fin 6 → K} (hv : IsArc v)
    (x : Fin 11) (z : Fin 10) {y : Finset (Fin 11) → K}
    (hy : InChowdhuryLeftKernel v 2 y) :
    InChowdhuryLeftKernel (projectFrom (projectFrom v x) z) 2 (twoCenterKernel x z y) ∧
      InFanKernelD (projectFrom (projectFrom v x) z) 2 (twoCenterKernel x z y) := by
  have heq : twoCenterKernel x z y = projectedKernel z 2 (projectedKernel x 2 y) := by
    funext T
    simp only [twoCenterKernel, projectedKernel, sign_square, one_mul, twoCenter_union_map]
  rw [heq]
  have h := projectedKernel_twice_mem (m := 9) (r := 2) (by decide) hv x z hy
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
    exact one_ne_zero (by linear_combination h3 - h)
  exact ⟨h.1, h.2.1 h2 rfl⟩

private theorem pair_product_projectFrom {n d : ℕ} (hnd : d + 2 ≤ n)
    {v : Fin (n + 1) → Fin (d + 3) → K} (hv : IsArc v) (x : Fin (n + 1)) :
    ∃ c : K, c ≠ 0 ∧ ∀ (T U : Finset (Fin n)), U.card = 2 →
      (∏ u ∈ U, detRow v (x.succAbove u) (insert x (T.map x.succAboveOrderEmb.toEmbedding))) =
        c * ∏ u ∈ U, detRow (projectFrom v x) u T := by
  obtain ⟨c, hc, hdet⟩ := detRow_projectFrom hnd hv x
  refine ⟨c ^ 2, pow_ne_zero _ hc, ?_⟩
  intro T U hU
  simp_rw [hdet]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hU, mul_pow, sign_square, mul_one]

/-- The scalar relating original and projected five-set weights works for every pair of
determinant indices and every subset of the remaining labels. -/
theorem twoCenter_fiveSetWeight {v : Fin 11 → Fin 6 → K} (hv : IsArc v)
    (x : Fin 11) (z : Fin 10) (y : Finset (Fin 11) → K) :
    ∃ c : K, c ≠ 0 ∧ ∀ A U : Finset (Fin 9), U.card = 2 →
      fiveSetWeight (A.map (twoCenterEmbedding x z).toEmbedding)
        (fun T => y (centerPair x z ∪ T) *
          ∏ u ∈ U.map (twoCenterEmbedding x z).toEmbedding, detRow v u (centerPair x z ∪ T)) =
      c * fiveSetWeight A (fun T => twoCenterKernel x z y T *
        ∏ u ∈ U, detRow (projectFrom (projectFrom v x) z) u T) := by
  have hv₁ := isArc_projectFrom (m := 10) (k := 5) (by decide) hv x
  obtain ⟨a, ha, h₁⟩ := pair_product_projectFrom (n := 10) (d := 3) (by decide) hv x
  obtain ⟨b, hb, h₂⟩ := pair_product_projectFrom (n := 9) (d := 2) (by decide) hv₁ z
  refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
  intro A U hU
  unfold fiveSetWeight
  rw [Finset.powersetCard_map, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h₁' := h₁ (insert z (T.map z.succAboveOrderEmb.toEmbedding))
    (U.map z.succAboveOrderEmb.toEmbedding) (by simpa using hU)
  rw [Finset.prod_map, Finset.prod_map] at h₁'
  simp only [RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply] at h₁'
  simp only [Finset.mapEmbedding_apply, RelEmbedding.coe_toEmbedding, twoCenterKernel,
    twoCenter_union_map, Finset.prod_map]
  rw [show (∏ u ∈ U, detRow v (twoCenterEmbedding x z u)
      (insert x ((insert z (T.map z.succAboveOrderEmb.toEmbedding)).map
        x.succAboveOrderEmb.toEmbedding))) = _ from h₁', h₂ _ _ hU]
  ring

end TruthMines.FanSubfieldObstruction
