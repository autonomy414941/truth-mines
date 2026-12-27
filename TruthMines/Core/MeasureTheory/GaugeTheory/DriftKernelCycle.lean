module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernelPath
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Nonstationary cycles and the spatial drift test

A closed path is split into two nonempty paths, with possibly different
laws at every site. This file prices the product of all cycle masses in
a disjoint family once a lower bound on their lengths is known.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel

open _root_.MeasureTheory SlabPowers Finset

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- A path may be parenthesized in any order. -/
inductive Path (r : ℝ) : Measure X → Measure X → C(X × X, ℝ) → ℕ → Prop where
  | one {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {K : C(X × X, ℝ)} (hn : mean μ K 1) (hr : 0 ≤ r) (ha : hs μ ν (K-1) ≤ r^2) :
      Path r μ ν K 1
  | append {μ ν σ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      [IsProbabilityMeasure σ] {K L : C(X × X, ℝ)} {n m : ℕ}
      (g : Path r μ ν K n) (h : Path r ν σ L m) :
      Path r μ σ (join ν K L) (n+m)

variable {μ ν : Measure X} {K L : C(X × X, ℝ)} {r : ℝ} {n m : ℕ}

theorem Path.bound (h : Path r μ ν K n) : Bound μ ν K (r^n) := by
  induction h with
  | one hn hr ha => rw [pow_one]; exact edge hn hr ha
  | append _ _ ih ij => rw [pow_add]; exact ih.comp ij

theorem Path.loop [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Path r μ ν K n) (g : Path r ν μ L m) :
    |close μ ν K L - 1| ≤ r^(n+m) := by
  rw [pow_add]
  exact h.bound.cycle g.bound

/-- Any return with unit spatial and time increments has length at
least 12s, on either 3s or 6s times the side (4s)^3. -/
theorem period {s k : ℕ} (hs : 0 < s) (hk : 0 < k)
    (hx : 4*s ∣ k) (ht : 3*s ∣ k ∨ 6*s ∣ k) : 12*s ≤ k := by
  have hp : 3*s ∣ k := by
    rcases ht with h|h
    · exact h
    · exact dvd_trans (by exact ⟨2, by ring⟩) h
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,h⟩ := hp
  have h0 : s*(4*a) = s*(3*b) := by linarith
  have h1 := Nat.eq_of_mul_eq_mul_left hs h0
  have h2 : 0 < a := Nat.pos_of_mul_pos_left hk
  have h3 : 3 ≤ a := by omega
  calc
    _ = 4*s*3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h3

def loss (z : ℝ) := z/(1-z)

theorem positive_mass {x z : ℝ} (hz : z < 1) (hx : |x-1| ≤ z) : 0 < x := by
  linarith only [hz, (abs_le.mp hx).1]

theorem log_mass {x z : ℝ} (hz : z < 1) (hx : |x-1| ≤ z) :
    |Real.log x| ≤ loss z := by
  have hp := positive_mass hz hx
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hz' := (abs_nonneg _).trans hx
  have hden : 0 < 1-z := by linarith
  have e := Real.log_le_sub_one_of_pos hden
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at he
  have h₁ := one_div_le_one_div_of_le hden (show 1-z ≤ x by linarith)
  rw [one_div, one_div] at h₁
  have h₂ : (1-z)⁻¹ - 1 = loss z := by unfold loss; field_simp; ring
  have h₃ : z ≤ loss z := by
    unfold loss
    rw [le_div_iff₀ hden]
    nlinarith
  have h₄ := Real.log_le_sub_one_of_pos hp
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,he,hu]

theorem family {I : Type*} [Fintype I] (a : I → ℝ) {z : ℝ} (hz : z < 1)
    (h : ∀ i, |a i-1| ≤ z) :
    0 < ∏ i, a i ∧ |Real.log (∏ i, a i)| ≤ Fintype.card I * loss z := by
  have hp (i : I) (_ : i ∈ univ) := positive_mass hz (h i)
  refine ⟨prod_pos hp,?_⟩
  rw [Real.log_prod (fun i hi => (hp i hi).ne')]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s := (univ : Finset I)) (fun i _ => log_mass hz (h i)))

theorem familySize {I : Type*} [Fintype I] (len : I → ℕ) (d n : ℕ)
    (hd : 0 < d) (hl : ∀ i, d ≤ len i) (ht : ∑ i, len i ≤ d*n) :
    Fintype.card I ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ hd
  have h := (sum_le_sum (s := (univ : Finset I)) fun i _ => hl i).trans ht
  simpa [Nat.mul_comm] using h

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel
