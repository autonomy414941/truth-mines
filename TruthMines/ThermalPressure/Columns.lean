module

public import TruthMines.ThermalPressure.Data
public import TruthMines.ThermalPressure.Ensemble
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Mode

/-!
# Finite thermal columns and a Rényi bound with the full numerator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open TruthMines.Core.InformationTheory

variable (T : ThermalTransfer H)

/-- Unnormalized partition function on a finite set of spectral columns. -/
def partialZ (p : ℕ) (s : Finset T.Index) : ℝ := ∑ i ∈ s, T.value i ^ p

variable {m t : ℕ} {s : Finset T.Index}

/-- Use the actual eigenvectors and renormalize their weights. -/
def columns (h : 0 < partialZ T (2*m) s) : Ensemble H s where
  e i := T.basis i
  ortho := T.basis.orthonormal.comp (fun i : s => i.val) Subtype.val_injective
  u i := T.value i ^ m / Real.sqrt (partialZ T (2*m) s)
  nonneg i := div_nonneg (pow_nonneg (T.nonneg _) _) (Real.sqrt_nonneg _)
  total := by
    simp only [div_pow, Real.sq_sqrt h.le, ← pow_mul, mul_comm m 2, ← Finset.sum_div]
    rw [Finset.sum_coe_sort (f := fun i => T.value i ^ (2*m))]
    exact div_self h.ne'

theorem columns_weight (h : 0 < partialZ T (2*m) s) (i : s) :
    (columns T h).u i ^ 2 = T.value i ^ (2*m) / partialZ T (2*m) s := by
  simp only [columns, div_pow, Real.sq_sqrt h.le, ← pow_mul, mul_comm m 2]

private theorem columns_value_pos (h : 0 < partialZ T (2*m) s) (hm : 0 < m)
    (i : s) (hi : 0 < (columns T h).law.w i) : 0 < T.value i := by
  change 0 < (columns T h).u i ^ 2 at hi
  rw [columns_weight] at hi
  refine (T.nonneg _).lt_of_ne ?_
  intro hz
  rw [← hz, zero_pow (by omega : 2*m ≠ 0), zero_div] at hi
  exact lt_irrefl _ hi

/-- The comparison law uses the *full* partition function at time t,
and hence is only a subprobability on the retained columns. -/
theorem entropy_columns (h : 0 < partialZ T (2*m) s) (ht : 0 < t) (hm : t < 2*m) :
    (columns T h).law.entropy ≤
      (↑(2*m : ℕ) * Real.log (T.Z t) - t * Real.log (partialZ T (2*m) s)) /
        ((↑(2*m : ℕ) : ℝ) - t) := by
  let p := (columns T h).law
  have hq : ∑ i : s, T.mass t i ≤ 1 := by
    rw [Finset.sum_coe_sort]
    exact sum_le_hasSum _ (fun i _ => T.mass_nonneg ht i) (T.hasSum_mass ht)
  have hg := p.gibbs (fun i => T.mass t i) (fun i => T.mass_nonneg ht _) hq
    (fun i hi => div_pos (pow_pos (columns_value_pos T h (by omega) i hi) _) (T.pos t ht))
  have he : p.mean (fun i => (↑(2*m : ℕ) : ℝ) * -Real.log (T.mass t i)) =
      p.mean (fun i => t * -Real.log (p.w i) +
        (↑(2*m : ℕ) * Real.log (T.Z t) - t * Real.log (partialZ T (2*m) s))) := by
    refine p.congr fun i hi => ?_
    have hv := columns_value_pos T h (by omega) i hi
    rw [show p.w i = _ from columns_weight T h i, ThermalTransfer.mass,
      Real.log_div (pow_pos hv _).ne' (T.pos t ht).ne',
      Real.log_div (pow_pos hv _).ne' h.ne', Real.log_pow, Real.log_pow]
    ring
  rw [p.mul, p.add, p.mul, p.const] at he
  change p.entropy ≤ _
  rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hm))]
  unfold Law.entropy at *
  linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) (2*m))]

theorem columns_ratio {r : ℝ} (hr : 0 ≤ r) (h : 0 < partialZ T (2*m) s) (i j : s)
    (hij : r * T.value i ≤ T.value j) :
    r^m * (columns T h).u i ≤ (columns T h).u j := by
  simp only [columns, ← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg hr (T.nonneg _)) hij _) (Real.sqrt_nonneg _)

end TruthMines.ThermalPressure
