module

public import TruthMines.Core.NumberTheory.ContinuedFractions.Basic
public import TruthMines.Core.NumberTheory.ContinuedFractions.Normalized
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Infinite regular continued fractions

Index the partial quotients from zero. The sequence x consists of the
values [0; dᵢ, dᵢ₊₁, ...]. Existence uses compactness of the product
of the unit intervals. A determinant calculation controls both errors
in the continuant matrix and gives uniqueness.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ContinuedFractions

open Set Filter Matrix Core.Combinatorics.Words

variable {d : ℕ → ℤ} {b : ℕ} {x y : ℕ → ℝ}

structure Expansion (d : ℕ → ℤ) (x : ℕ → ℝ) : Prop where
  range : ∀ i, x i ∈ Icc 0 1
  step : ∀ i, x i * ((d i : ℝ) + x (i+1)) = 1

private theorem finite_expansion (hd : Alphabet d b) (n : ℕ) :
    ∃ x : ℕ → ℝ, (∀ i, x i ∈ Icc 0 1) ∧ ∀ i < n, x i * ((d i : ℝ) + x (i+1)) = 1 := by
  induction n generalizing d with
  | zero => exact ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, he⟩ := ih (d := fun i => d (i+1)) (fun i => hd _)
    have h : 1 ≤ (d 0 : ℝ) + y 0 :=
      (show 1 ≤ (d 0 : ℝ) by exact_mod_cast (hd 0).1).trans
        (le_add_of_nonneg_right (hy 0).1)
    have h' := zero_lt_one.trans_le h
    let x (i : ℕ) := Nat.casesOn (motive := fun _ => ℝ) i ((d 0 : ℝ) + y 0)⁻¹ y
    refine ⟨x, ?_, ?_⟩
    · rintro (_|i)
      · exact ⟨inv_nonneg.mpr h'.le, inv_le_one_of_one_le₀ h⟩
      · exact hy i
    · rintro (_|i) hi
      · exact inv_mul_cancel₀ h'.ne'
      · exact he i (by omega)

theorem Alphabet.exists_expansion (hd : Alphabet d b) : ∃ x, Expansion d x := by
  let S := (Set.univ : Set ℕ).pi fun _ => Icc (0 : ℝ) 1
  let T (i : ℕ) := {x : ℕ → ℝ | x i * ((d i : ℝ) + x (i+1)) = 1}
  have hs : IsCompact S := isCompact_univ_pi (fun i => isCompact_Icc)
  have ht (i : ℕ) : IsClosed (T i) := isClosed_eq ((continuous_apply i).mul
    (continuous_const.add (continuous_apply (i+1)))) continuous_const
  have hf (u : Finset ℕ) : (S ∩ ⋂ i ∈ u, T i).Nonempty := by
    obtain ⟨n, hn⟩ := u.exists_nat_subset_range
    obtain ⟨z, hz, he⟩ := finite_expansion hd n
    exact ⟨z, fun i _ => hz i, mem_iInter₂.mpr fun i hi => he i (Finset.mem_range.mp (hn hi))⟩
  obtain ⟨z, hz, he⟩ := hs.inter_iInter_nonempty T ht hf
  exact ⟨z, fun i => hz i (mem_univ i), fun i => mem_iInter.mp he i⟩

namespace Expansion

variable (hx : Expansion d x)

include hx

theorem positive (i : ℕ) : 0 < x i :=
  lt_of_le_of_ne (hx.range i).1 (fun h => by have := hx.step i; simp [← h] at this)

theorem transfer (i k : ℕ) :
    x i * ((word d i k 0 0 : ℝ) + word d i k 0 1 * x (i+k)) =
      word d i k 1 0 + word d i k 1 1 * x (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [word_left, word_left d i k 1, word_right, word_right, ← Nat.add_assoc]
    push_cast
    linear_combination ((d (i+k) : ℝ) + x (i+k+1))*ih -
      (x i * word d i k 0 1 - word d i k 1 1) * hx.step (i+k)

variable (hd : Alphabet d b)
include hd

theorem lt_one (i : ℕ) : x i < 1 := by
  apply lt_of_le_of_ne (hx.range i).2
  intro h
  have he := hx.step i
  rw [h, one_mul] at he
  linarith only [he, hx.positive (i+1), (show (1 : ℝ) ≤ d i by exact_mod_cast (hd i).1)]

theorem errors (i k : ℕ) :
    |x i * (word d i k 0 0 : ℝ) - word d i k 1 0| ≤ (q d i k : ℝ)⁻¹ ∧
    |x i * (word d i k 0 1 : ℝ) - word d i k 1 1| ≤ (q d i k : ℝ)⁻¹ := by
  let D := (word d i k 0 0 : ℝ) + word d i k 0 1 * x (i+k)
  have hq : (q d i k : ℝ) = word d i k 0 0 := by simp [q, product]
  have hq' : 0 < (q d i k : ℝ) := by exact_mod_cast hd.q_pos i k
  have hD : (q d i k : ℝ) ≤ D := by
    rw [hq]
    exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast hd.nonneg i k 0 1)
      (hx.range _).1)
  have hm : 0 < D := hq'.trans_le hD
  have he := hx.transfer i k
  have h₁ : (x i * (word d i k 0 0 : ℝ) - word d i k 1 0) * D =
      (word d i k).det * x (i+k) := by
    rw [det_fin_two]
    unfold D
    push_cast
    linear_combination (word d i k 0 0 : ℝ)*he
  have h₂ : (x i * (word d i k 0 1 : ℝ) - word d i k 1 1) * D =
      -((word d i k).det : ℝ) := by
    rw [det_fin_two]
    unfold D
    push_cast
    linear_combination (word d i k 0 1 : ℝ)*he
  have hu : |((word d i k).det : ℝ)| = 1 := by
    rw [word_det, Int.cast_pow, abs_pow]; simp
  apply And.intro <;> refine le_trans ?_ (inv_anti₀ hq' hD) <;>
    rw [← one_div, le_div_iff₀ hm, ← abs_of_pos hm, ← abs_mul]
  · rw [h₁, abs_mul, hu, one_mul, abs_of_nonneg (hx.range _).1]
    exact (hx.range _).2
  · rw [h₂, abs_neg, hu]

theorem close (i k : ℕ) :
    |x i - center d i k| ≤ ((q d i k : ℝ)⁻¹)^2 := by
  have hq : (q d i k : ℝ) = word d i k 0 0 := by simp [q, product]
  have hq' : 0 < (q d i k : ℝ) := by exact_mod_cast hd.q_pos i k
  have hc : (center d i k : ℝ) = (word d i k 1 0 : ℝ) / (q d i k : ℝ) := by
    rw [center, norm_entry, Rat.cast_div, product, liftMat_apply, Rat.cast_intCast]
  rw [hc, ← mul_div_cancel_right₀ (x i) hq'.ne', ← sub_div, abs_div, abs_of_pos hq', sq,
    ← div_eq_mul_inv]
  have he := (hx.errors hd i k).1
  rw [← hq] at he
  exact div_le_div_of_nonneg_right he hq'.le

omit hx in
theorem q_tends (i : ℕ) : Tendsto (fun k => (q d i k : ℝ)) atTop atTop := by
  have ht : Tendsto (fun k : ℕ => k/2) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (2*n)] with k hk
    omega
  apply tendsto_atTop_mono _ ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp ht)
  intro k
  change (2 : ℝ)^(k/2) ≤ (q d i k : ℝ)
  rw [q, product, liftMat_apply, Rat.cast_intCast]
  exact_mod_cast hd.lower i k

open scoped Topology in
theorem tendsto (i : ℕ) : Tendsto (fun k => (center d i k : ℝ)) atTop (𝓝 (x i)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz := ((q_tends hd i).inv_tendsto_atTop).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hz
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hz
  rw [Real.dist_eq, abs_sub_comm]
  exact hx.close hd i k

theorem unique (hy : Expansion d y) : x = y := by
  funext i
  exact tendsto_nhds_unique (hx.tendsto hd i) (hy.tendsto hd i)

end Expansion

/-- The value [0; d₀,d₁,…] as the limit of finite continued fractions. -/
theorem Expansion.value_eq (hx : Expansion d x) (hd : Alphabet d b) :
    value d = x 0 := (hx.tendsto hd 0).limUnder_eq

end TruthMines.Core.NumberTheory.ContinuedFractions
