/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.HaarLocalChart
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The exponential chord envelope from the actual compact Haar volume bound. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Finset Set

namespace TruthMines.Results.YangMills4DMassGap.HaarLocalChart

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem exists_laplace_bound (len : G → ℝ) (hc : Continuous len) (hn : ∀ g, 0 ≤ len g)
    (d : ℕ) (B : ℝ) (hB : 0 < B)
    (hball : ∀ r, 0 < r → (groupHaar G).real (lengthBall len 1 r) ≤ B*r^d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ E, 0 < E →
      (∫ g, Real.exp (-len g/E) ∂groupHaar G) ≤ C*E^d := by
  let a (k : ℕ) : ℝ := (k+1:ℝ)^d*Real.exp (-(k:ℝ))
  have ha (k : ℕ) : 0 ≤ a k := by positivity
  have hs : Summable a := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul d zero_lt_one)
    apply (h.mul_left (Real.exp 1)).congr
    intro k
    dsimp [a]
    rw [Nat.cast_add,Nat.cast_one]
    rw [← mul_assoc, mul_comm (Real.exp 1) _, mul_assoc, ← Real.exp_add]
    ring_nf
  let C := max 1 (B * ∑' k, a k)
  refine ⟨C,le_max_left _ _,?_⟩
  intro E hE
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let N : ℕ := ⌊M/E⌋₊+1
  let S (k : ℕ) := lengthBall len 1 (((k:ℝ)+1)*E)
  let F (k : ℕ) := (S k).indicator (fun _ : G => Real.exp (-(k:ℝ)))
  have hS (k : ℕ) : MeasurableSet (S k) := measurableSet_lengthBall len hc _ _
  have hF (k : ℕ) : Integrable (F k) (groupHaar G) :=
    (integrable_const _).indicator (hS k)
  have henv : ∀ g, Real.exp (-len g/E) ≤ ∑ k ∈ range N,F k g := by
    intro g
    have hM' : len g ≤ M := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hn g)] using hM g (mem_univ g)
    let k : ℕ := ⌊len g/E⌋₊
    have hk : k ∈ range N := by
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hM' hE.le))
    have hlo : (k:ℝ) ≤ len g/E := Nat.floor_le (div_nonneg (hn g) hE.le)
    have hhi : len g/E < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hg : g ∈ S k := by
      change len (1⁻¹*g) ≤ ((k:ℝ)+1)*E
      simp only [inv_one,one_mul]
      exact ((div_lt_iff₀ hE).mp hhi).le
    calc
      _ ≤ Real.exp (-(k:ℝ)) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      _ = F k g := (indicator_of_mem hg (fun _ : G => Real.exp (-(k:ℝ)))).symm
      _ ≤ _ := single_le_sum (f := fun j => F j g)
        (fun j _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) hk
  have hInt : Integrable (fun g => Real.exp (-len g/E)) (groupHaar G) :=
    (Real.continuous_exp.comp (hc.neg.div_const E)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : Integrable (fun g => ∑ k ∈ range N,F k g) (groupHaar G) :=
    integrable_finsetSum _ fun k _ => hF k
  have hterm (k : ℕ) : (∫ g,F k g ∂groupHaar G) ≤ B*E^d*a k := by
    change (∫ g,(S k).indicator (fun _ : G => Real.exp (-(k:ℝ))) g ∂groupHaar G) ≤ _
    rw [integral_indicator_const _ (hS k), smul_eq_mul]
    have hb := hball (((k:ℝ)+1)*E) (by positivity)
    calc
      _ ≤ (B*(((k:ℝ)+1)*E)^d)*Real.exp (-(k:ℝ)) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = _ := by rw [mul_pow]; unfold a; ring
  calc
    _ ≤ ∫ g,∑ k ∈ range N,F k g ∂groupHaar G := integral_mono hInt hsum henv
    _ = ∑ k ∈ range N, ∫ g,F k g ∂groupHaar G := integral_finsetSum _ fun k _ => hF k
    _ ≤ ∑ k ∈ range N,B*E^d*a k := sum_le_sum fun k _ => hterm k
    _ = B*E^d*(∑ k ∈ range N,a k) := by rw [mul_sum]
    _ ≤ B*E^d*(∑' k,a k) :=
      mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun k _ => ha k)) (by positivity)
    _ = (B*(∑' k,a k))*E^d := by ring
    _ ≤ C*E^d := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end TruthMines.Results.YangMills4DMassGap.HaarLocalChart
