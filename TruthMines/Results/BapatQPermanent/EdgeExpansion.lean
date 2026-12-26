module

public import Mathlib.Analysis.Matrix.Order

/-!
# Products of pair factors against a positive semidefinite matrix

Expanding each factor gives a sum of quadratic forms. Induction over
the factors compares the terms of degree at least two without having
to enumerate subsets.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BapatQPermanent.EdgeExpansion

open Matrix

section Expansion

variable {ι E : Type*} [Fintype ι] {K : Matrix ι ι ℝ}

private theorem quadratic_nonneg (hK : K.PosSemidef) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, K i j * (x i * x j) := by
  simpa [dotProduct, mulVec, Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc]
    using hK.dotProduct_mulVec_nonneg x

def full (K : Matrix ι ι ℝ) (z : E → ι → ℝ) (s : Finset E) (x : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, K i j * (x i * x j) * ∏ e ∈ s, (1 + t * (z e i * z e j))

def linear (K : Matrix ι ι ℝ) (z : E → ι → ℝ) (s : Finset E) (x : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, K i j * (x i * x j) * (1 + t * ∑ e ∈ s, z e i * z e j)

private theorem full_insert [DecidableEq E] (z : E → ι → ℝ)
    {s : Finset E} {e : E} (he : e ∉ s) (x : ι → ℝ) (t : ℝ) :
    full K z (insert e s) x t =
      full K z s x t + t * full K z s (fun i => x i * z e i) t := by
  simp only [full, Finset.prod_insert he, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem linear_insert [DecidableEq E] (z : E → ι → ℝ)
    {s : Finset E} {e : E} (he : e ∉ s) (x : ι → ℝ) (t : ℝ) :
    linear K z (insert e s) x t =
      linear K z s x t + t * full K z s (fun i => x i * z e i) 0 := by
  simp only [linear, full, Finset.sum_insert he, zero_mul, add_zero, Finset.prod_const_one,
    mul_one, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [← Finset.mul_sum]
  ring

private theorem full_mono (hK : K.PosSemidef) (z : E → ι → ℝ)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (s : Finset E) (x : ι → ℝ) :
    0 ≤ full K z s x u ∧ full K z s x u ≤ full K z s x t := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simpa [full] using quadratic_nonneg hK x
  | @insert e s he ih =>
    rw [full_insert z he, full_insert z he]
    let y := fun i => x i * z e i
    exact ⟨add_nonneg (ih x).1 (mul_nonneg hu (ih y).1),
      add_le_add (ih x).2 (mul_le_mul hut (ih y).2 (ih y).1 (hu.trans hut))⟩

/-- Once the constant and linear terms have been removed, every remaining
power gains at least a factor of t/u when the parameter increases. -/
theorem tail_mono (hK : K.PosSemidef) (z : E → ι → ℝ)
    {u t a b : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ha : 0 ≤ a) (hab : b * u ≤ a * t)
    (s : Finset E) (x : ι → ℝ) :
    b * (full K z s x u - linear K z s x u) ≤
      a * (full K z s x t - linear K z s x t) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp [full, linear]
  | @insert e s he ih =>
    rw [full_insert z he, full_insert z he, linear_insert z he, linear_insert z he]
    let y := fun i => x i * z e i
    have h := mul_le_mul hab (sub_le_sub (full_mono hK z hu hut s y).2
      (le_refl (full K z s y 0))) (sub_nonneg.mpr (full_mono hK z le_rfl hu s y).2)
      (mul_nonneg ha (hu.trans hut))
    dsimp [y] at h
    linarith only [ih x, h]

end Expansion

variable {n : ℕ}

theorem schur_psd {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef)
    (s : Finset (Fin n)) :
    (Matrix.of fun π τ : Equiv.Perm (Fin n) => ∏ i ∈ s, A (π i) (τ i)).PosSemidef := by
  induction s using Finset.induction_on with
  | empty =>
    simpa [vecMulVec] using posSemidef_vecMulVec_self_star (fun _ : Equiv.Perm (Fin n) => (1 : ℝ))
  | @insert i s hi ih =>
    convert (h.submatrix (fun π : Equiv.Perm (Fin n) => π i)).hadamard ih using 1
    ext π τ
    simp [Finset.prod_insert hi]

end TruthMines.Results.BapatQPermanent.EdgeExpansion
