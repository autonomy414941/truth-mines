module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Reverse Minkowski Inequality for Nonnegative Slices

Shared `ℓ^a` functional and reverse Minkowski inequality for `0 < a < 1` on finite types
(allowing identically zero rows), used across `ManyAdder`, `AdderSquare`, and `AdderCube`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.Analysis.ReverseMinkowski

open Finset Function Real
open scoped Classical

variable {Ω ι : Type} [Fintype Ω] {a : ℝ} {f : Ω → ℝ}

/-- The `ℓ^a` functional `(∑ x, f x ^ a)^(1/a)` on nonnegative weights. -/
def lp (a : ℝ) (f : Ω → ℝ) : ℝ := (∑ x, f x ^ a) ^ a⁻¹

theorem lp_nonneg (a : ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ lp a f :=
  rpow_nonneg (sum_nonneg fun x _ ↦ rpow_nonneg (hf x) a) _

theorem lp_power (ha : 0 < a) (hf : ∀ x, 0 ≤ f x) : lp a f ^ a = ∑ x, f x ^ a :=
  rpow_inv_rpow (sum_nonneg (fun x _ ↦ rpow_nonneg (hf x) _)) ha.ne'

theorem lp_scale (ha : 0 < a) (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c) :
    lp a (fun x ↦ c * f x) = c * lp a f := by
  simp only [lp, mul_rpow hc (hf _), ← mul_sum]
  rw [mul_rpow (by positivity) (sum_nonneg fun _ _ ↦ rpow_nonneg (hf _) _),
    rpow_rpow_inv hc ha.ne']

private theorem lp_normalized (ha : 0 < a) (hf : ∀ x, 0 ≤ f x) (hp : 0 < lp a f) :
    ∑ x, (f x / lp a f) ^ a = 1 := by
  simp only [div_rpow (hf _) hp.le, ← sum_div, ← lp_power ha hf]
  exact div_self (by positivity)

/-- Reverse Minkowski inequality for `0 < a < 1`, allowing identically zero rows. -/
theorem reverse_minkowski [Fintype ι] (ha : 0 < a) (hu : a < 1)
    (F : ι → Ω → ℝ) (hf : ∀ i x, 0 ≤ F i x) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∑ i, lp a (F i) * c i) ≤ lp a (fun x ↦ ∑ i, c i * F i x) := by
  let T := ∑ i, lp a (F i) * c i
  let G (x : Ω) := ∑ i, c i * F i x
  have hG (x) : 0 ≤ G x := sum_nonneg fun _ _ ↦ mul_nonneg (hc _) (hf _ _)
  have hl (i) := lp_nonneg a (hf i)
  by_cases ht : T ≤ 0
  · exact ht.trans (lp_nonneg a hG)
  have hp := lt_of_not_ge ht
  let w (i) := lp a (F i) * c i / T
  have hw (i) : 0 ≤ w i := div_nonneg (mul_nonneg (hl _) (hc _)) hp.le
  have he : ∑ i, w i = 1 := by
    unfold w
    rw [← sum_div]
    exact div_self hp.ne'
  let u (i : ι) (x : Ω) := F i x / lp a (F i)
  have hu' (i x) : 0 ≤ u i x := div_nonneg (hf i x) (hl i)
  have hv (i) : ∑ x, w i * u i x ^ a = w i := by
    rw [← mul_sum]
    rcases (hl i).eq_or_lt with hz | hz
    · simp [w, ← hz]
    rw [show ∑ x, u i x ^ a = 1 from lp_normalized ha (hf i) hz, mul_one]
  have hb (x) : ∑ i, w i * u i x ^ a ≤ (G x / T) ^ a := by
    have hh := (concaveOn_rpow ha.le hu.le).le_map_sum (fun i _ ↦ hw i) he
      (p := fun i ↦ u i x) (fun i _ ↦ Set.mem_Ici.mpr (hu' i x))
    simp only [smul_eq_mul] at hh
    refine hh.trans (rpow_le_rpow (sum_nonneg (fun i _ ↦ mul_nonneg (hw i) (hu' i x))) ?_ ha.le)
    rw [show G x = _ from rfl, sum_div]
    apply sum_le_sum
    intro i _
    unfold w u
    rcases (hl i).eq_or_lt with hz | hz
    · simpa [← hz] using div_nonneg (mul_nonneg (hc i) (hf i x)) hp.le
    exact le_of_eq (by field_simp)
  have hh := sum_le_sum (s := univ) (fun x _ ↦ hb x)
  rw [sum_comm] at hh
  simp only [hv, he, div_rpow (hG _) hp.le, ← sum_div] at hh
  rw [le_div_iff₀ (rpow_pos_of_pos hp _), one_mul] at hh
  exact (rpow_le_rpow_iff hp.le (lp_nonneg a hG) ha).mp (hh.trans_eq (lp_power ha hG).symm)

end TruthMines.Core.Analysis.ReverseMinkowski
