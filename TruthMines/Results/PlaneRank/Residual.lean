module

public import TruthMines.Results.PlaneRank.Counts
public import TruthMines.Results.PlaneRank.Flags
public import TruthMines.Results.PlaneRank.Triple

/-!
# Interactions through flags

Restrict the point terminals to a line and the line terminals to a
pencil with center off that line. Contraction of the two cross blocks
then gives the negative product of two disequality tests.
-/

@[expose] public section

open Matrix Finset Configuration Configuration.ProjectivePlane
open scoped Classical

namespace TruthMines.Results.PlaneRank

variable (K : Type*) [Field K] {P L : Type*} [Membership P L]
  [Fintype P] [Fintype L] [ProjectivePlane P L]

theorem triple_count (h : (order P L : K) = 0) (x y z : P) :
    ∑ t, incidence K P L z t * (outside K P L x t * outside K P L y t) =
      -triple (outside K P L) x y z := by
  let E := outside K P L
  have hp : ∑ t, E x t * E y t = 0 :=
    outside_pair_sum K (P := Dual L) (L := Dual P) (by rwa [ProjectivePlane.Dual.order]) x y
  have hi (t : L) : incidence K P L z t = 1 - E z t := by
    rw [show E z t = _ from outside_eq K z t]
    ring
  simp_rw [hi, sub_mul, one_mul, sum_sub_distrib]
  rw [hp, zero_sub]
  simp only [triple, E, mul_comm (outside K P L z _)]

theorem triple_line (h : (order P L : K) = 0) (x y z : P) (H : L)
    (hx : x ∈ H) (hy : y ∈ H) :
    triple (outside K P L) x y z = if x = y then 0 else outside K P L z H := by
  have hh := avoiding K h x y z H hx hy
  rw [triple_count K h] at hh
  split at hh <;> simp_all

omit [ProjectivePlane P L] in
private theorem flag_product (x y : P) (l m : L) :
    ∑ a : Flag P L,
      (outside K P L x a.val.2 * outside K P L a.val.1 l) *
        (outside K P L a.val.1 m * outside K P L y a.val.2) =
      ∑ u, outside K P L u l * outside K P L u m *
        (∑ t, incidence K P L u t * (outside K P L x t * outside K P L y t)) := by
  let E := outside K P L
  let A := incidence K P L
  change ∑ a : Flag P L, (E x a.val.2 * E a.val.1 l) * (E a.val.1 m * E y a.val.2) =
      ∑ u, E u l * E u m * (∑ t, A u t * (E x t * E y t))
  rw [sum_flags (fun a : P × L => (E x a.2 * E a.1 l) * (E a.1 m * E y a.2))]
  apply sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases ht : u ∈ t
  · simp [A, incidence, ht]
    ring
  · simp [A, incidence, ht]

theorem residual_submatrix {G : Type*} (h : (order P L : K) = 0) (b : G → P × L) :
    let a : Flag P L → P × L := Subtype.val
    let E := outside K P L
    wires E b b + wires E b a * wires E a b = (residual E).submatrix b b := by
  ext i j
  simp only [Matrix.add_apply, mul_apply, wires, of_apply, submatrix_apply,
    flag_product, triple_count K h, residual, mul_neg, sum_neg_distrib, sub_eq_add_neg]

theorem residual_bound (h : (order P L : K) = 0) :
    let E := outside K P L
    (order P L)^3 + (residual E).rank ≤ E.rank ^ 2 := by
  let E := outside K P L
  let a : Flag P L → P × L := Subtype.val
  let b := id (α := P × L)
  have he := pivot (wires E a a) (wires E a b) (wires E b a) (wires E b b)
  replace he := he.trans (Nat.add_le_add_right (wires_bound E a b) _)
  have hr := residual_submatrix K h b
  rw [hr, card_flags, card_points P L] at he
  have hf := flag_rank (P := P) (L := L) K
  rw [card_points P L, card_lines P L] at hf
  let f := (wires E a a + 1).rank
  change _ + (residual E).rank ≤ E.rank ^ 2 + f at he
  change f + 1 ≤ _ at hf
  change _ + (residual E).rank ≤ E.rank ^ 2
  nlinarith

private theorem contraction (h : (order P L : K) = 0)
    (x y z : P) (l m H : L) (hx : x ∈ H) (hy : y ∈ H)
    (hz : z ∉ H) (hl : z ∈ l) (hm : z ∈ m) :
    ∑ a : Flag P L,
      (outside K P L x a.val.2 * outside K P L a.val.1 l) *
        (outside K P L a.val.1 m * outside K P L y a.val.2) =
      -(if x = y then 0 else 1 : K) * (if l = m then 0 else 1) := by
  rw [flag_product]
  simp only [avoiding K h x y _ H hx hy]
  by_cases hxy : x = y
  · simp [hxy]
  simp only [ite_eq_right hxy, neg_mul, one_mul]
  have hd : ∑ u, incidence K P L u H * (outside K P L u l * outside K P L u m) =
      if l = m then 0 else -(1 : K) := by
    have hc := avoiding K (P := Dual L) (L := Dual P)
      (by rwa [ProjectivePlane.Dual.order]) l m H z hl hm
    change _ = if l = m then 0 else -outside K P L z H at hc
    rw [show outside K P L z H = 1 by simp [outside, hz]] at hc
    exact hc
  have hc : ∀ u, outside K P L u l * outside K P L u m * -outside K P L u H =
      incidence K P L u H * (outside K P L u l * outside K P L u m) -
        outside K P L u l * outside K P L u m := by
    intro u
    rw [outside_eq K u H]
    ring
  simp_rw [hc]
  rw [sum_sub_distrib, hd, outside_pair_sum K h, sub_zero]
  split <;> simp

theorem residual_entry {G : Type*} (h : (order P L : K) = 0) (b : G → P × L)
    (z : P) (H : L) (hz : z ∉ H) (hx : ∀ i, (b i).1 ∈ H) (hl : ∀ i, z ∈ (b i).2)
    (i j : G) :
    let a : Flag P L → P × L := Subtype.val
    (wires (outside K P L) b a * wires (outside K P L) a b) i j =
      -(if (b i).1 = (b j).1 then 0 else 1 : K) * (if (b i).2 = (b j).2 then 0 else 1) := by
  dsimp only
  rw [mul_apply]
  exact contraction K h _ _ z _ _ H (hx i) (hx j) hz (hl i) (hl j)

end TruthMines.Results.PlaneRank
