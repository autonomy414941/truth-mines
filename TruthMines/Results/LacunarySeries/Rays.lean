module

public import TruthMines.Results.LacunarySeries.Statement
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Module.Submodule.Union
import TruthMines.Core.NumberTheory.ABC.HeightBounds

/-!
# An exposed ray among the bases

Proportional logarithmic vectors would make the quotients of suitable
powers have bounded height. Northcott then gives an equality of positive
powers. We can therefore expose one base by a linear functional even if
the whole family satisfies multiplicative relations.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type} [Fintype d]

private theorem height_quotient {u y : K} (hu : Supported S u) (hy : Supported S y)
    {r : ℝ} (hr : 0 < r) (he : vector S u = r • vector S y) (n : ℕ) :
    height (u ^ n / y ^ ⌊(n : ℝ) * r⌋₊) ≤ height y := by
  let m := ⌊(n : ℝ) * r⌋₊
  let z := u ^ n / y ^ m
  have hzmean := ABC.hasMean_height_div z 1
  have hymean := ABC.hasMean_height_div y 1
  simp only [map_one, div_one] at hzmean hymean
  refine hzmean.le hymean fun v => ?_
  have hlog : log (v.abv u) = r * log (v.abv y) := by
    by_cases hv : v ∈ S
    · have h := congrFun he ⟨v,hv⟩
      simp only [vector, localSize, Pi.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ v.weight_pos.ne' (h.trans (mul_left_comm _ _ _))
    simp [hu.out v hv, hy.out v hv]
  have hlog' : log (v.abv z) = ((n : ℝ) * r - m) * log (v.abv y) := by
    unfold z
    rw [map_div₀, log_div (v.abv.pos (hu.pow n).ne).ne' (v.abv.pos (hy.pow m).ne).ne',
      map_pow, map_pow, log_pow, log_pow, hlog]
    ring
  have hp : 0 ≤ (n : ℝ) * r - m := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hl : (n : ℝ) * r - m ≤ 1 := by
    have := Nat.lt_floor_add_one (n * r)
    unfold m
    linarith
  rcases le_total (v.abv z) 1 with h | h
  · rw [max_eq_right h, log_one]
    exact log_nonneg (le_max_right _ _)
  rw [max_eq_left h, hlog']
  exact (mul_le_mul_of_nonneg_left (log_le_log (v.abv.pos hy.ne) (le_max_left _ _)) hp).trans
    (mul_le_of_le_one_left (log_nonneg (le_max_right _ _)) hl)

theorem powers_of_proportional {u y : K} (hu : Supported S u) (hy : Supported S y)
    (v : S) (hv : v.val.abv u < 1)
    {r : ℝ} (hr : 0 < r) (he : vector S u = r • vector S y) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ u ^ a = y ^ b := by
  let m : ℕ → ℕ := fun n => ⌊(n : ℝ) * r⌋₊
  let f : ℕ → K := fun n => u ^ n / y ^ m n
  have hf (n : ℕ) : Height.logHeight₁ (f n) ≤ height y * Module.finrank ℚ K := by
    have h := height_quotient hu hy hr he n
    rw [height_eq] at h
    exact (div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)).mp h
  obtain ⟨i, j, hij, heq⟩ := (NumberField.finite_setOfPred_logHeight₁_le K
    (height y * Module.finrank ℚ K)).exists_lt_map_eq_of_forall_mem (f := f) hf
  have hm : m i ≤ m j := Nat.floor_mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hij.le) hr.le)
  have he' : u ^ (j - i) = y ^ (m j - m i) := by
    rw [pow_sub₀ _ hu.ne hij.le, pow_sub₀ _ hy.ne hm, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_eq_div_iff (pow_ne_zero _ hu.ne) (pow_ne_zero _ hy.ne)]
    have h := (div_eq_div_iff (pow_ne_zero _ hy.ne) (pow_ne_zero _ hy.ne)).mp heq
    rw [h.symm, mul_comm]
  refine ⟨j-i, m j-m i, Nat.sub_pos_of_lt hij, Nat.pos_of_ne_zero fun hz => ?_, he'⟩
  rw [hz, pow_zero] at he'
  have h := pow_lt_one₀ (v.val.abv.nonneg u) hv (Nat.sub_pos_of_lt hij).ne'
  rw [← map_pow, he', map_one] at h
  exact lt_irrefl _ h

theorem vector_neg {u : K} (S : Marks K) (σ : K →+* ℂ) (hu : u ≠ 0) (h : ‖σ u‖ < 1) :
    vector S u (evaluation S σ) < 0 :=
  mul_neg_of_pos_of_neg (Place.weight_pos _) (log_neg ((evaluation S σ).val.abv.pos hu) h)

theorem cone_constant {ι : Type} [Finite ι] {α : ι → K} {i : ι}
    {F : (S → ℝ) →L[ℝ] ℝ} (hf : ∀ j, j ≠ i → 0 < F (vector S (α j))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, j ≠ i → ‖vector S (α j)‖ ≤ C * F (vector S (α j)) := by
  obtain ⟨C,hC⟩ := (Set.finite_range
    fun j => ‖vector S (α j)‖ / F (vector S (α j))).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun j hj => (div_le_iff₀ (hf j hj)).mp
    ((hC (Set.mem_range_self j)).trans (le_max_left _ _))⟩

theorem exposed {ι : Type} [Finite ι] [Nonempty ι] {u : ι → K} (σ : K →+* ℂ)
    (hu : ∀ i, Supported S (u i)) (h : ∀ i, ‖σ (u i)‖ < 1) (hs : Separate u) :
    ∃ i, ∃ F : (S → ℝ) →L[ℝ] ℝ, F (vector S (u i)) = 0 ∧
      ∀ j, j ≠ i → 0 < F (vector S (u j)) := by
  let v := evaluation S σ
  let w := fun i => vector S (u i)
  let a := fun i => -w i v
  have ha (i : ι) : 0 < a i := neg_pos.mpr (vector_neg S σ (hu i).ne (h i))
  let p := fun i => (a i)⁻¹ • w i
  have hp : Function.Injective p := by
    intro i j hij
    by_contra hne
    have h' : w i = (a i / a j) • w j := by
      have hh := congrArg (fun z => a i • z) hij
      simpa only [p, smul_smul, mul_inv_cancel₀ (ha i).ne', one_smul, div_eq_mul_inv] using hh
    obtain ⟨m, n, hm, hn, e⟩ := powers_of_proportional (hu i) (hu j) v (h i)
      (div_pos (ha i) (ha j)) h'
    exact hs i j hne m n hm hn e
  obtain ⟨L, hL⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun ij : {ij : ι × ι // ij.1 ≠ ij.2} => p ij.val.1 - p ij.val.2)
    (fun ij => sub_ne_zero.mpr (hp.ne ij.prop))
  obtain ⟨i, _, hi⟩ := Set.exists_min_image Set.univ (fun j => L (p j))
    Set.finite_univ Set.univ_nonempty
  let F : (S → ℝ) →ₗ[ℝ] ℝ := L + L (p i) • LinearMap.proj v
  have e (j) : F (w j) = a j * (L (p j) - L (p i)) := by
    change L (w j) + L (p i) * w j v = _
    have h' : a j * L (p j) = L (w j) := by
      rw [← smul_eq_mul, ← map_smul, show a j • p j = w j from smul_inv_smul₀ (ha j).ne' _]
    rw [mul_sub, h']
    unfold a
    ring
  refine ⟨i, F.toContinuousLinearMap, ?_, ?_⟩
  · change F (w i) = 0
    rw [e, sub_self, mul_zero]
  · intro j hj
    have hne : L (p i) ≠ L (p j) := by
      have hl := hL ⟨(i,j),hj.symm⟩
      rw [map_sub] at hl
      exact sub_ne_zero.mp hl
    change 0 < F (w j)
    rw [e]
    exact mul_pos (ha j) (sub_pos.mpr ((hi j (Set.mem_univ _)).lt_of_ne hne))

end TruthMines.LacunarySeries
