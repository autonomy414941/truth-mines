module

public import TruthMines.Results.FixedOrderBases.Calibration

/-! # Making projections independent by an integral shear -/

@[expose] public section

open Finset Submodule Module
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T R : Type} [Fintype R]

noncomputable def wall (d : T → Option R → ℤ) (f : R ↪ T) :=
  span ℚ (Set.range fun j => fun i => (d (f j) i : ℚ))

def pole (D : ℤ) (u : R → ℤ) (i : Option R) : ℚ :=
  i.elim 1 fun j => -D * (u j : ℚ)

/-- The possible poles span the ambient space, whereas the old columns
in a projection test number one less than the dimension. -/
theorem pole_exists (d : T → Option R → ℤ) (f : R ↪ T) {D : ℤ} (hD : D ≠ 0) :
    ∃ u, pole D u ∉ wall d f := by
  by_contra! h
  have he : wall d f = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℚ (Option R)).span_eq, span_le]
    rintro _ ⟨_ | i, rfl⟩
    · have h0 : pole D (0 : R → ℤ) = Pi.single none 1 := by
        ext (_ | j) <;> simp [pole]
      rw [Pi.basisFun_apply, ← h0]
      exact h _
    · have hs : pole D (Pi.single i 1) - pole D (0 : R → ℤ) =
          (-(D : ℚ)) • Pi.single (some i) (1 : ℚ) := by
        ext (_ | j)
        · simp [pole]
        · by_cases hj : j = i <;> simp [pole, hj]
      have hd := (wall d f).sub_mem (h (Pi.single i 1)) (h 0)
      rw [hs] at hd
      rw [Pi.basisFun_apply]
      exact ((wall d f).smul_mem_iff (neg_ne_zero.mpr (by exact_mod_cast hD : (D : ℚ) ≠ 0))).mp hd
  have ht : finrank ℚ (wall d f) ≤ Fintype.card R := finrank_range_le_card _
  rw [he, finrank_top, finrank_pi, Fintype.card_option] at ht
  omega

omit [Fintype R] in
lemma pole_line (D : ℤ) (x y : R → ℤ) (n : ℕ) :
    pole D (x + (n : ℤ) • (y - x)) = pole D x + (n : ℚ) • (pole D y - pole D x) := by
  ext (_ | i) <;> simp [pole]
  ring

/-- A relation in the projected columns would give either a relation
in the old columns or the avoided pole in their span. -/
theorem project_free {d : T → Option R → ℤ} (f : R ↪ T) (h : Free d f)
    (D : ℤ) (u : R → ℤ) (hu : pole D u ∉ wall d f) :
    Free (tail (shear d D u)) f := by
  intro x hx
  let c := ∑ j, d (f j) none * x j
  have he (i : R) : ∑ j, d (f j) (some i) * x j = -D * u i * c := by
    have hh := hx i
    change ∑ j, (d (f j) (some i) + D * u i * d (f j) none) * x j = 0 at hh
    simp_rw [add_mul, mul_assoc (D * u i), sum_add_distrib, ← mul_sum] at hh
    rw [neg_mul, neg_mul, eq_neg_iff_add_eq_zero]
    exact hh
  by_cases hc : c = 0
  · apply h
    rintro (_ | i)
    · exact hc
    · rw [he, hc, mul_zero]
  · have hv : (c : ℚ) • pole D u = ∑ j, (x j : ℚ) • (fun i => (d (f j) i : ℚ)) := by
      ext (_ | i)
      · simp [pole, Finset.sum_apply, c, mul_comm]
      · simp only [pole, Option.elim_some, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        have ht : ∑ j, (d (f j) (some i) : ℚ) * x j = -(D : ℚ) * u i * c := by
          exact_mod_cast he i
        simp_rw [mul_comm (x _ : ℚ)]
        rw [ht]
        ring
    exfalso
    apply hu
    apply ((wall d f).smul_mem_iff (by exact_mod_cast hc : (c : ℚ) ≠ 0)).mp
    rw [hv]
    exact (wall d f).sum_mem fun j _ =>
      (wall d f).smul_mem _ (subset_span ⟨j, rfl⟩)

end TruthMines.Results.FixedOrderBases
