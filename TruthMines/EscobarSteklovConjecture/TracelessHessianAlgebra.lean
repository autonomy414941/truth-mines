import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Traceless Symmetric Hessian Algebra

Basis-free finite-dimensional linear algebra for the sharp traceless-Hessian bound:
if `H : Fin (n + 1) → Fin (n + 1) → ℝ` is symmetric (`H i j = H j i`) and traceless
(`∑ i, H i i = 0`), and `e : Fin (n + 1) → ℝ` is a unit vector (`∑ i, e i ^ 2 = 1`), then
```
  ∑ i, (∑ j, H i j * e j) ^ 2 ≤ (n / (n + 1) : ℝ) * ∑ i, ∑ j, H i j ^ 2.
```
This sharpens the naive Cauchy–Schwarz bound `‖H e‖^2 ≤ ‖H‖_F^2` by the dimensional factor
`n / (n + 1)` whenever `Δ u = 0`.
-/

set_option autoImplicit false

namespace TruthMines.EscobarSteklovConjecture

open scoped BigOperators

/-- Cauchy–Schwarz inequality for finite sums on `Fin m → ℝ`. -/
lemma fin_cauchy_schwarz_sq {m : ℕ} (a b : Fin m → ℝ) :
    (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i ^ 2) * (∑ i, b i ^ 2) := by
  have hnonneg :
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid :
      ∑ i : Fin m, ∑ j : Fin m, (a i * b j - a j * b i) ^ 2 =
        2 * ((∑ i, a i ^ 2) * (∑ i, b i ^ 2) - (∑ i, a i * b i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 :
        ∑ i : Fin m, ∑ j : Fin m, (a i * b j) ^ 2 =
          (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 :
        ∑ i : Fin m, ∑ j : Fin m, (a j * b i) ^ 2 =
          (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h3 :
        ∑ i : Fin m, ∑ j : Fin m, 2 * (a i * b j) * (a j * b i) =
          2 * (∑ i, a i * b i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3]
    ring
  linarith

/-- Frobenius Cauchy–Schwarz inequality for `(n + 1) × (n + 1)` matrices. -/
lemma matrix_frob_cauchy_schwarz_sq {m : ℕ} (A B : Fin m → Fin m → ℝ) :
    (∑ i, ∑ j, A i j * B i j) ^ 2 ≤
      (∑ i, ∑ j, A i j ^ 2) * (∑ i, ∑ j, B i j ^ 2) := by
  have h := fin_cauchy_schwarz_sq (m := m * m)
    (fun k => A ⟨k.val / m, Nat.div_lt_of_lt_mul k.isLt⟩ ⟨k.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      intro hm; subst hm; exact Nat.not_lt_zero _ k.isLt))⟩)
    (fun k => B ⟨k.val / m, Nat.div_lt_of_lt_mul k.isLt⟩ ⟨k.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      intro hm; subst hm; exact Nat.not_lt_zero _ k.isLt))⟩)
  -- Easier: double-sum proof directly without `Fin (m * m)` reindexing.
  clear h
  have hnonneg :
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        (A i j * B k l - A k l * B i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid :
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        (A i j * B k l - A k l * B i j) ^ 2) =
        2 * ((∑ i, ∑ j, A i j ^ 2) * (∑ k, ∑ l, B k l ^ 2) -
          (∑ i, ∑ j, A i j * B i j) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 :
        (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, (A i j * B k l) ^ 2) =
          (∑ i, ∑ j, A i j ^ 2) * (∑ k, ∑ l, B k l ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have h2 :
        (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, (A k l * B i j) ^ 2) =
          (∑ i, ∑ j, A i j ^ 2) * (∑ k, ∑ l, B k l ^ 2) := by
      have hswap :
          (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, (A k l * B i j) ^ 2) =
            (∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m, (A k l * B i j) ^ 2) := by
        calc (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, (A k l * B i j) ^ 2)
            = (∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, ∑ l : Fin m, (A k l * B i j) ^ 2) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = (∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, (A k l * B i j) ^ 2) :=
                Finset.sum_comm
          _ = (∑ k : Fin m, ∑ i : Fin m, ∑ l : Fin m, ∑ j : Fin m, (A k l * B i j) ^ 2) := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
                  Finset.sum_comm
          _ = (∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m, (A k l * B i j) ^ 2) := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      rw [hswap, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h3 :
        (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          2 * (A i j * B k l) * (A k l * B i j)) =
          2 * (∑ i, ∑ j, A i j * B i j) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h1, h2, h3]
    ring
  linarith

/-- Sharp basis-free bound for a traceless symmetric `(n + 1) × (n + 1)` matrix acting on
a unit vector `e`:
`‖H e‖^2 ≤ (n / (n + 1)) * ‖H‖_F^2`. -/
theorem traceless_symm_row_normSq_le {n : ℕ} (hn : 1 ≤ n)
    (H : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hSymm : ∀ i j, H i j = H j i)
    (hTrace : ∑ i, H i i = 0)
    (e : Fin (n + 1) → ℝ)
    (he : ∑ i, e i ^ 2 = 1) :
    ∑ i, (∑ j, H i j * e j) ^ 2 ≤
      ((n : ℝ) / ((n : ℝ) + 1)) * ∑ i, ∑ j, H i j ^ 2 := by
  let v : Fin (n + 1) → ℝ := fun i => ∑ j, H i j * e j
  let α : ℝ := ∑ i, v i * e i
  let w : Fin (n + 1) → ℝ := fun i => v i - α * e i
  have hwe : ∑ i, w i * e i = 0 := by
    simp only [w, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hee : ∑ i, e i * e i = 1 := by simpa [sq] using he
    rw [hee, mul_one]
    dsimp [α]
    ring
  have hv_sq : ∑ i, v i ^ 2 = α ^ 2 + ∑ i, w i ^ 2 := by
    have hw_sq : ∑ i, w i ^ 2 = ∑ i, v i ^ 2 - α ^ 2 := by
      calc ∑ i, (v i - α * e i) ^ 2
          = ∑ i, (v i ^ 2 - 2 * α * (v i * e i) + α ^ 2 * e i ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i, v i ^ 2) - 2 * α * (∑ i, v i * e i) + α ^ 2 * (∑ i, e i ^ 2) := by
              have h2a : ∑ i, 2 * α * (v i * e i) = 2 * α * ∑ i, v i * e i := by
                rw [← Finset.mul_sum]
              have ha2 : ∑ i, α ^ 2 * e i ^ 2 = α ^ 2 * ∑ i, e i ^ 2 := by
                rw [← Finset.mul_sum]
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h2a, ha2]
        _ = (∑ i, v i ^ 2) - 2 * α * α + α ^ 2 * 1 := by rw [he]
        _ = ∑ i, v i ^ 2 - α ^ 2 := by ring
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  let c : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  let B : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j =>
    α * (c * (e i * e j) - (1 / (n : ℝ)) * (if i = j then 1 else 0)) +
      (c / 2) * (w i * e j + e i * w j)
  have hHB : ∑ i, ∑ j, H i j * B i j = c * (∑ i, v i ^ 2) := by
    have h1 : ∑ i, ∑ j, H i j * (e i * e j) = α := by
      simp only [α, v, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i, ∑ j, H i j * (if i = j then (1 : ℝ) else 0) = 0 := by
      simp [mul_ite, hTrace]
    have h3 : ∑ i, ∑ j, H i j * (w i * e j + e i * w j) = 2 * ∑ i, w i ^ 2 := by
      have ha : ∑ i, ∑ j, H i j * (w i * e j) = ∑ i, w i * v i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [v, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hb : ∑ i, ∑ j, H i j * (e i * w j) = ∑ j, w j * v j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [v, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hSymm i j]; ring
      have hvw : ∑ i, w i * v i = ∑ i, w i ^ 2 := by
        have hwae : ∑ i, w i * (α * e i) = α * ∑ i, w i * e i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        calc ∑ i, w i * v i = ∑ i, (w i ^ 2 + w i * (α * e i)) := by
              refine Finset.sum_congr rfl fun i _ => by simp only [w]; ring
          _ = (∑ i, w i ^ 2) + ∑ i, w i * (α * e i) := Finset.sum_add_distrib
          _ = (∑ i, w i ^ 2) + α * ∑ i, w i * e i := by rw [hwae]
          _ = ∑ i, w i ^ 2 := by rw [hwe, mul_zero, add_zero]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [ha, hb, hvw]
      ring
    have hsplit : ∑ i, ∑ j, H i j * B i j =
        α * (c * (∑ i, ∑ j, H i j * (e i * e j)) -
          (1 / (n : ℝ)) * (∑ i, ∑ j, H i j * (if i = j then (1 : ℝ) else 0))) +
          (c / 2) * (∑ i, ∑ j, H i j * (w i * e j + e i * w j)) := by
      have hlhs : ∑ i, ∑ j, H i j * B i j =
          ∑ i, ∑ j, (α * c * (H i j * (e i * e j)) -
            α * (1 / (n : ℝ)) * (H i j * (if i = j then (1 : ℝ) else 0)) +
            (c / 2) * (H i j * (w i * e j + e i * w j))) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          dsimp [B]; ring
      rw [hlhs]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hsplit, h1, h2, h3]
    calc α * (c * α - (1 / (n : ℝ)) * 0) + (c / 2) * (2 * ∑ i, w i ^ 2)
        = c * (α ^ 2 + ∑ i, w i ^ 2) := by ring
      _ = c * ∑ i, v i ^ 2 := by rw [hv_sq]
  have hBB : ∑ i, ∑ j, B i j ^ 2 ≤ c * (∑ i, v i ^ 2) := by
    let B1 : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j =>
      α * (c * (e i * e j) - (1 / (n : ℝ)) * (if i = j then 1 else 0))
    let B2 : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j =>
      (c / 2) * (w i * e j + e i * w j)
    have hB12 : ∑ i, ∑ j, B1 i j * B2 i j = 0 := by
      have hA : ∑ i, ∑ j, (e i * e j) * (w i * e j + e i * w j) = 0 := by
        have hx : ∑ i, ∑ j, e i * e j * (w i * e j) = (∑ i, w i * e i) * (∑ j, e j ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hy : ∑ i, ∑ j, e i * e j * (e i * w j) = (∑ i, e i ^ 2) * (∑ j, w j * e j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [mul_add, Finset.sum_add_distrib, hx, hy, hwe, zero_mul, mul_zero, add_zero]
      have hB : ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * (w i * e j + e i * w j) = 0 := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        calc ∑ i, (w i * e i + e i * w i)
            = 2 * ∑ i, w i * e i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hwe, mul_zero]
      have hsplit12 : ∑ i, ∑ j, B1 i j * B2 i j =
          α * (c / 2) * (c * ∑ i, ∑ j, (e i * e j) * (w i * e j + e i * w j) -
            (1 / (n : ℝ)) * ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * (w i * e j + e i * w j)) := by
        have hlhs : ∑ i, ∑ j, B1 i j * B2 i j =
            ∑ i, ∑ j, (α * (c / 2) * (c * ((e i * e j) * (w i * e j + e i * w j))) -
              α * (c / 2) * ((1 / (n : ℝ)) * ((if i = j then (1 : ℝ) else 0) * (w i * e j + e i * w j)))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            dsimp [B1, B2]; ring
        rw [hlhs]
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      rw [hsplit12, hA, hB]
      ring
    have hB1sq : ∑ i, ∑ j, B1 i j ^ 2 = c * α ^ 2 := by
      have hee : ∑ i, ∑ j, (e i * e j) ^ 2 = 1 := by
        calc ∑ i, ∑ j, (e i * e j) ^ 2
            = (∑ i, e i ^ 2) * (∑ j, e j ^ 2) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = 1 := by rw [he, mul_one]
      have hed : ∑ i, ∑ j, (e i * e j) * (if i = j then (1 : ℝ) else 0) = 1 := by
        simp [mul_ite]
        simpa [sq] using he
      have hdd : ∑ i, ∑ j : Fin (n + 1), (if i = j then (1 : ℝ) else 0) ^ 2 = (n : ℝ) + 1 := by
        simp
      have hsplitB1 : ∑ i, ∑ j, B1 i j ^ 2 =
          α ^ 2 * (c ^ 2 * (∑ i, ∑ j, (e i * e j) ^ 2) -
            2 * c * (1 / (n : ℝ)) * (∑ i, ∑ j, (e i * e j) * (if i = j then (1 : ℝ) else 0)) +
            (1 / (n : ℝ)) ^ 2 * (∑ i, ∑ j : Fin (n + 1), (if i = j then (1 : ℝ) else 0) ^ 2)) := by
        have hlhs : ∑ i, ∑ j, B1 i j ^ 2 =
            ∑ i, ∑ j, (α ^ 2 * (c ^ 2 * (e i * e j) ^ 2) -
              α ^ 2 * (2 * c * (1 / (n : ℝ)) * ((e i * e j) * (if i = j then (1 : ℝ) else 0))) +
              α ^ 2 * ((1 / (n : ℝ)) ^ 2 * (if i = j then (1 : ℝ) else 0) ^ 2)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            dsimp [B1]; ring
        rw [hlhs]
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      rw [hsplitB1, hee, hed, hdd]
      dsimp [c]
      field_simp [hn_pos.ne']
      ring
    have hB2sq : ∑ i, ∑ j, B2 i j ^ 2 = (c ^ 2 / 2) * ∑ i, w i ^ 2 := by
      have hwe1 : ∑ i, ∑ j, (w i * e j) ^ 2 = ∑ i, w i ^ 2 := by
        calc ∑ i, ∑ j, (w i * e j) ^ 2
            = (∑ i, w i ^ 2) * (∑ j, e j ^ 2) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ i, w i ^ 2 := by rw [he, mul_one]
      have hwe2 : ∑ i, ∑ j, (e i * w j) ^ 2 = ∑ i, w i ^ 2 := by
        rw [Finset.sum_comm]
        calc ∑ j, ∑ i, (e i * w j) ^ 2
            = (∑ j, w j ^ 2) * (∑ i, e i ^ 2) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i, w i ^ 2 := by rw [he, mul_one]
      have hwe3 : ∑ i, ∑ j, 2 * (w i * e j) * (e i * w j) = 0 := by
        calc ∑ i, ∑ j, 2 * (w i * e j) * (e i * w j)
            = 2 * ((∑ i, w i * e i) * (∑ j, w j * e j)) := by
                rw [Finset.sum_mul]
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [hwe, zero_mul, mul_zero]
      calc ∑ i, ∑ j, B2 i j ^ 2
          = (c / 2) ^ 2 * (∑ i, ∑ j, (w i * e j + e i * w j) ^ 2) := by
            simp only [B2, mul_pow, Finset.mul_sum]
        _ = (c / 2) ^ 2 * (2 * ∑ i, w i ^ 2) := by
            simp_rw [add_sq, Finset.sum_add_distrib]
            rw [hwe1, hwe2, hwe3]
            ring
        _ = (c ^ 2 / 2) * ∑ i, w i ^ 2 := by ring
    have hBsplit : ∑ i, ∑ j, B i j ^ 2 = (∑ i, ∑ j, B1 i j ^ 2) + (∑ i, ∑ j, B2 i j ^ 2) := by
      calc ∑ i, ∑ j, (B1 i j + B2 i j) ^ 2
          = (∑ i, ∑ j, B1 i j ^ 2) + 2 * (∑ i, ∑ j, B1 i j * B2 i j) +
              (∑ i, ∑ j, B2 i j ^ 2) := by
            simp_rw [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i, ∑ j, B1 i j ^ 2) + (∑ i, ∑ j, B2 i j ^ 2) := by rw [hB12, mul_zero, add_zero]
    have hc_le_two : c ^ 2 / 2 ≤ c := by
      have hc_le2 : c ≤ 2 := by
        dsimp [c]
        rw [div_le_iff₀ hn_pos]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hc_pos : 0 ≤ c := by positivity
      nlinarith
    have hw_nonneg : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ i, ∑ j, B i j ^ 2
        = c * α ^ 2 + (c ^ 2 / 2) * ∑ i, w i ^ 2 := by rw [hBsplit, hB1sq, hB2sq]
      _ ≤ c * α ^ 2 + c * ∑ i, w i ^ 2 := by nlinarith
      _ = c * (α ^ 2 + ∑ i, w i ^ 2) := by ring
      _ = c * ∑ i, v i ^ 2 := by rw [hv_sq]
  by_cases hv0 : ∑ i, v i ^ 2 = 0
  · rw [show ∑ i, (∑ j, H i j * e j) ^ 2 = 0 from hv0]
    positivity
  · have hv_pos : 0 < ∑ i, v i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv0)
    have hc_pos : 0 < c := by positivity
    have hcs := matrix_frob_cauchy_schwarz_sq H B
    rw [hHB] at hcs
    have hcs' : (c * ∑ i, v i ^ 2) ^ 2 ≤ (∑ i, ∑ j, H i j ^ 2) * (c * ∑ i, v i ^ 2) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hBB (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hcv_pos : 0 < c * ∑ i, v i ^ 2 := mul_pos hc_pos hv_pos
    have hdiv : c * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, H i j ^ 2 := by
      nlinarith
    have hinv : ((n : ℝ) / ((n : ℝ) + 1)) * c = 1 := by
      dsimp [c]
      field_simp [hn_pos.ne', hn1_pos.ne']
    calc ∑ i, (∑ j, H i j * e j) ^ 2
        = ((n : ℝ) / ((n : ℝ) + 1)) * (c * ∑ i, v i ^ 2) := by
            have hvv : ((n : ℝ) / ((n : ℝ) + 1)) * (c * ∑ i, v i ^ 2) = ∑ i, v i ^ 2 := by
              rw [← mul_assoc, hinv, one_mul]
            exact hvv.symm
      _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) * ∑ i, ∑ j, H i j ^ 2 := by
            gcongr

/-- Scalar-level Young inequality for a traceless harmonic Hessian:
if `frobSq ≥ ((n + 1) / n) * rowSq` (equivalently `rowSq ≤ (n / (n + 1)) * frobSq`), then
for any `gradSq ≥ 0`, `prodAbs ≤ √(gradSq * rowSq)`, and `ε > 0`,
`2 * prodAbs ≤ (n / (n + 1)) * ε * gradSq + ε⁻¹ * frobSq`. -/
theorem traceless_hessian_directional_young {n : ℕ} (hn : 1 ≤ n)
    {prodAbs gradSq rowSq frobSq ε : ℝ}
    (hgrad : 0 ≤ gradSq) (hfrob : 0 ≤ frobSq) (hε : 0 < ε)
    (hprod : prodAbs ^ 2 ≤ gradSq * rowSq)
    (hrow : rowSq ≤ ((n : ℝ) / ((n : ℝ) + 1)) * frobSq) :
    2 * prodAbs ≤ (((n : ℝ) / ((n : ℝ) + 1)) * ε) * gradSq + ε⁻¹ * frobSq := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hfac_pos : 0 < (n : ℝ) / ((n : ℝ) + 1) := div_pos hn_pos hn1_pos
  have h1 : prodAbs ^ 2 ≤ (((n : ℝ) / ((n : ℝ) + 1)) * ε * gradSq) * (ε⁻¹ * frobSq) := by
    have heq : (((n : ℝ) / ((n : ℝ) + 1)) * ε * gradSq) * (ε⁻¹ * frobSq) =
        gradSq * (((n : ℝ) / ((n : ℝ) + 1)) * frobSq) := by
      field_simp [hε.ne']
    rw [heq]
    exact le_trans hprod (mul_le_mul_of_nonneg_left hrow hgrad)
  have ha : 0 ≤ ((n : ℝ) / ((n : ℝ) + 1)) * ε * gradSq := by positivity
  have hb : 0 ≤ ε⁻¹ * frobSq := by positivity
  nlinarith [sq_nonneg (((n : ℝ) / ((n : ℝ) + 1)) * ε * gradSq - ε⁻¹ * frobSq),
    sq_nonneg (2 * prodAbs - (((n : ℝ) / ((n : ℝ) + 1)) * ε * gradSq + ε⁻¹ * frobSq))]

end TruthMines.EscobarSteklovConjecture
