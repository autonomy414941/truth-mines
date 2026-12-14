import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Damped Linking Kernel and Convex Ruzsa Packing for Reverse Brunn–Minkowski

This module establishes two foundational pillars of our unconditional formalization of an
explicit universal upper bound on **Milman's Reverse Brunn–Minkowski Constant** (`C_{70}`):

1. **Kuperberg's Damped Linking Kernel Bound (`damped_linking_kernel_abs_le_one`)**:
   Every solution `f : ℝ → ℝ` to the `SO(n, n)` Gauss–Kuperberg linking differential equation
   `cosh α * f'' α + 2 * n * sinh α * f' α + n^2 * cosh α * f α = 0`
   with `f 0 = 1` and `f' 0 = 0` satisfies `|f α| ≤ 1` for all `α ∈ ℝ`, via the Lyapunov energy
   `E(α) = f'(α)^2 + n^2 * f(α)^2`.

2. **Convex Ruzsa Packing Inequality on `Fin n → ℝ` (`convex_ruzsa_packing_volume_le` and
   `subset_biUnion_two_smul_of_intersecting_packing`)**:
   For any convex set `B ⊆ (Fin n → ℝ)` and symmetric convex set `E ⊆ (Fin n → ℝ)`, any finite
   packing `F ⊆ B` whose translates `{a} + s • (B ∩ E)` (`a ∈ F`) are pairwise disjoint satisfies
   `(F.card : ENNReal) * volume (s • (B ∩ E)) ≤ volume ((1 + s) • B)`,
   and any maximal such packing covers `B` by translates `{a} + (2 * s) • E` (`a ∈ F`).
-/

namespace TruthMines.ReverseBrunnMinkowski

open Set MeasureTheory
open scoped Pointwise

section DampedLinkingKernel

/-- Elementary sign of `Real.sinh` on `[0, ∞)`. -/
lemma sinh_nonneg_of_nonneg {α : ℝ} (hα : 0 ≤ α) : 0 ≤ Real.sinh α := by
  rw [Real.sinh_eq]
  have h : Real.exp (-α) ≤ Real.exp α := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Elementary sign of `Real.sinh` on `(-∞, 0]`. -/
lemma sinh_nonpos_of_nonpos {α : ℝ} (hα : α ≤ 0) : Real.sinh α ≤ 0 := by
  rw [Real.sinh_eq]
  have h : Real.exp α ≤ Real.exp (-α) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Strict positivity of `Real.cosh`. -/
lemma cosh_pos_all (α : ℝ) : 0 < Real.cosh α := by
  rw [Real.cosh_eq]
  have h1 : 0 < Real.exp α := Real.exp_pos α
  have h2 : 0 < Real.exp (-α) := Real.exp_pos (-α)
  linarith

/--
**Kuperberg's Damped Oscillator Energy Bound**:
Let `f, f', f'' : ℝ → ℝ` satisfy `HasDerivAt f (f' α) α`, `HasDerivAt f' (f'' α) α`, and the
`SO(n, n)` linking ODE
`Real.cosh α * f'' α + 2 * (n : ℝ) * Real.sinh α * f' α + (n : ℝ) ^ 2 * Real.cosh α * f α = 0`
for all `α : ℝ`, with initial conditions `f 0 = 1` and `f' 0 = 0`.
Then `f' α ^ 2 + (n : ℝ) ^ 2 * f α ^ 2 ≤ (n : ℝ) ^ 2` for every `α : ℝ`.
-/
theorem damped_linking_energy_le
    (n : ℕ)
    (f f' f'' : ℝ → ℝ)
    (hf : ∀ α, HasDerivAt f (f' α) α)
    (hf' : ∀ α, HasDerivAt f' (f'' α) α)
    (hode : ∀ α,
      Real.cosh α * f'' α + 2 * (n : ℝ) * Real.sinh α * f' α +
        (n : ℝ) ^ 2 * Real.cosh α * f α = 0)
    (hf0 : f 0 = 1)
    (hf'0 : f' 0 = 0)
    (α : ℝ) :
    f' α ^ 2 + (n : ℝ) ^ 2 * f α ^ 2 ≤ (n : ℝ) ^ 2 := by
  let E : ℝ → ℝ := fun t => f' t * f' t + (n : ℝ) ^ 2 * (f t * f t)
  let E' : ℝ → ℝ := fun t => 2 * f' t * f'' t + 2 * (n : ℝ) ^ 2 * f t * f' t
  have hE_deriv : ∀ t, HasDerivAt E (E' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => f' s * f' s) (f'' t * f' t + f' t * f'' t) t := by
      change HasDerivAt (f' * f') (f'' t * f' t + f' t * f'' t) t
      exact (hf' t).mul (hf' t)
    have h2 : HasDerivAt (fun s => (n : ℝ) ^ 2 * (f s * f s))
        ((n : ℝ) ^ 2 * (f' t * f t + f t * f' t)) t := by
      have hff : HasDerivAt (fun s => f s * f s) (f' t * f t + f t * f' t) t := by
        change HasDerivAt (f * f) (f' t * f t + f t * f' t) t
        exact (hf t).mul (hf t)
      exact hff.const_mul ((n : ℝ) ^ 2)
    convert h1.add h2 using 1
    dsimp [E']
    ring
  have hE_cont : Continuous E :=
    continuous_iff_continuousAt.mpr fun t => (hE_deriv t).continuousAt
  have hE'_eq : ∀ t, Real.cosh t * E' t = -4 * (n : ℝ) * Real.sinh t * f' t ^ 2 := by
    intro t
    have ho := hode t
    have hlin : Real.cosh t * f'' t + (n : ℝ) ^ 2 * Real.cosh t * f t =
        -(2 * (n : ℝ) * Real.sinh t * f' t) := by linarith
    calc
      Real.cosh t * E' t
          = 2 * f' t * (Real.cosh t * f'' t + (n : ℝ) ^ 2 * Real.cosh t * f t) := by
              dsimp [E']; ring
      _ = 2 * f' t * (-(2 * (n : ℝ) * Real.sinh t * f' t)) := by rw [hlin]
      _ = -4 * (n : ℝ) * Real.sinh t * f' t ^ 2 := by ring
  have hE0 : E 0 = (n : ℝ) ^ 2 := by
    dsimp [E]
    rw [hf0, hf'0]
    ring
  suffices hgoal : E α ≤ E 0 by
    have hpow : E α = f' α ^ 2 + (n : ℝ) ^ 2 * f α ^ 2 := by dsimp [E]; ring
    linarith
  rcases le_total 0 α with hnonneg | hnonpos
  · refine image_le_of_deriv_right_le_deriv_boundary
      (B := fun _ => E 0) (B' := fun _ => 0)
      hE_cont.continuousOn
      (fun x _ => (hE_deriv x).hasDerivWithinAt)
      le_rfl
      continuousOn_const
      (fun x _ => hasDerivWithinAt_const x (Ici x) (E 0))
      (fun x hx => ?_)
      ⟨hnonneg, le_rfl⟩
    have hcosh : 0 < Real.cosh x := cosh_pos_all x
    have hprod : Real.cosh x * E' x ≤ 0 := by
      rw [hE'_eq x]
      have hsinh : 0 ≤ Real.sinh x := sinh_nonneg_of_nonneg hx.1
      have hnn : 0 ≤ 4 * (n : ℝ) * Real.sinh x * f' x ^ 2 :=
        mul_nonneg (mul_nonneg (by positivity) hsinh) (sq_nonneg (f' x))
      linarith
    exact nonpos_of_mul_nonpos_right hprod hcosh
  · let G : ℝ → ℝ := E ∘ Neg.neg
    let G' : ℝ → ℝ := fun t => E' (-t) * (-1)
    have hG_deriv : ∀ t, HasDerivAt G (G' t) t :=
      fun t => (hE_deriv (-t)).comp t (hasDerivAt_neg t)
    have hG_cont : Continuous G := hE_cont.comp continuous_neg
    have hG_le : G (-α) ≤ E 0 := by
      refine image_le_of_deriv_right_le_deriv_boundary
        (f := G) (f' := G') (B := fun _ => E 0) (B' := fun _ => 0)
        (a := 0) (b := -α)
        hG_cont.continuousOn
        (fun x _ => (hG_deriv x).hasDerivWithinAt)
        (by simp [G])
        continuousOn_const
        (fun x _ => hasDerivWithinAt_const x (Ici x) (E 0))
        (fun x hx => ?_)
        ⟨by linarith, le_rfl⟩
      have hcosh : 0 < Real.cosh (-x) := cosh_pos_all (-x)
      have hprod : 0 ≤ Real.cosh (-x) * E' (-x) := by
        rw [hE'_eq (-x)]
        have hsinh : 0 ≤ -Real.sinh (-x) := by
          have hs : Real.sinh (-x) ≤ 0 := sinh_nonpos_of_nonpos (neg_nonpos.mpr hx.1)
          linarith
        have hnn : 0 ≤ 4 * (n : ℝ) * (-Real.sinh (-x)) * f' (-x) ^ 2 :=
          mul_nonneg (mul_nonneg (by positivity) hsinh) (sq_nonneg (f' (-x)))
        linarith
      have hE'nn : 0 ≤ E' (-x) := nonneg_of_mul_nonneg_right hprod hcosh
      dsimp [G']
      linarith
    simpa [G] using hG_le

/--
**Uniform Amplitude Bound for Kuperberg's Linking Kernel**:
Under the hypotheses of `damped_linking_energy_le` with `1 ≤ n`, `|f α| ≤ 1` for all `α : ℝ`.
-/
theorem damped_linking_kernel_abs_le_one
    {n : ℕ} (hn : 1 ≤ n)
    (f f' f'' : ℝ → ℝ)
    (hf : ∀ α, HasDerivAt f (f' α) α)
    (hf' : ∀ α, HasDerivAt f' (f'' α) α)
    (hode : ∀ α,
      Real.cosh α * f'' α + 2 * (n : ℝ) * Real.sinh α * f' α +
        (n : ℝ) ^ 2 * Real.cosh α * f α = 0)
    (hf0 : f 0 = 1)
    (hf'0 : f' 0 = 0)
    (α : ℝ) :
    |f α| ≤ 1 := by
  have hen := damped_linking_energy_le n f f' f'' hf hf' hode hf0 hf'0 α
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsq : (n : ℝ) ^ 2 * f α ^ 2 ≤ (n : ℝ) ^ 2 * 1 ^ 2 := by
    have : 0 ≤ f' α ^ 2 := sq_nonneg (f' α)
    linarith
  have hfsq : f α ^ 2 ≤ 1 ^ 2 := le_of_mul_le_mul_left hsq (pow_pos hn_pos 2)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hfsq zero_le_one)

end DampedLinkingKernel

section ConvexRuzsaPacking

/--
Convex containment for Ruzsa translates: if `B` is convex, `0 < s`, `a ∈ B`, and
`u ∈ s • (B ∩ E)`, then `a + u ∈ (1 + s) • B`.
-/
lemma translate_smul_inter_subset_one_add_smul
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B E : Set V} (hB : Convex ℝ B) {s : ℝ} (hs : 0 < s)
    {a : V} (ha : a ∈ B) :
    ({a} : Set V) + s • (B ∩ E) ⊆ (1 + s) • B := by
  rintro _ ⟨x, hx, u, ⟨y, hy, rfl⟩, rfl⟩
  rw [mem_singleton_iff] at hx
  rw [hx]
  have h1s : 0 < 1 + s := by linarith
  have hw1 : 0 ≤ (1 : ℝ) / (1 + s) := by positivity
  have hw2 : 0 ≤ s / (1 + s) := by positivity
  have hwsum : (1 : ℝ) / (1 + s) + s / (1 + s) = 1 := by
    field_simp [ne_of_gt h1s]
  have hcomb : ((1 : ℝ) / (1 + s)) • a + (s / (1 + s)) • y ∈ B :=
    hB ha hy.1 hw1 hw2 hwsum
  refine ⟨((1 : ℝ) / (1 + s)) • a + (s / (1 + s)) • y, hcomb, ?_⟩
  change (1 + s) • (((1 : ℝ) / (1 + s)) • a + (s / (1 + s)) • y) = a + s • y
  rw [smul_add, smul_smul, smul_smul]
  have hne : 1 + s ≠ 0 := ne_of_gt h1s
  have hc1 : (1 + s) * (1 / (1 + s)) = 1 := mul_one_div_cancel hne
  have hc2 : (1 + s) * (s / (1 + s)) = s := mul_div_cancel₀ s hne
  rw [hc1, hc2, one_smul]

/--
Ruzsa covering from maximal packing: if `E` is centrally symmetric and convex, and
`F ⊆ B` is a subset such that every `x ∈ B` has `({x} + s • (B ∩ E)) ∩ ({a} + s • (B ∩ E))`
nonempty for some `a ∈ F`, then `B ⊆ ⋃ a ∈ F, ({a} + (2 * s) • E)`.
-/
lemma subset_biUnion_two_smul_of_intersecting_packing
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B E : Set V} (hE_conv : Convex ℝ E) (hE_symm : ∀ z ∈ E, -z ∈ E)
    (s : ℝ) (F : Finset V)
    (hmax : ∀ x ∈ B, ∃ a ∈ F,
      (({x} : Set V) + s • (B ∩ E)) ∩ (({a} : Set V) + s • (B ∩ E)) ≠ ∅) :
    B ⊆ ⋃ a ∈ F, (({a} : Set V) + (2 * s) • E) := by
  intro x hx
  obtain ⟨a, haF, hne⟩ := hmax x hx
  obtain ⟨w, hw1, hw2⟩ := nonempty_iff_ne_empty.mpr hne
  rcases hw1 with ⟨x', hx', u1, ⟨y1, hy1, rfl⟩, rfl⟩
  rcases hw2 with ⟨a', ha', u2, ⟨y2, hy2, rfl⟩, heq⟩
  rw [mem_singleton_iff] at hx' ha'
  dsimp only at heq
  rw [hx', ha'] at heq
  rw [mem_iUnion₂]
  refine ⟨a, haF, a, mem_singleton a, (2 * s) • ((1 / 2 : ℝ) • y2 + (1 / 2 : ℝ) • (-y1)), ?_, ?_⟩
  · refine ⟨(1 / 2 : ℝ) • y2 + (1 / 2 : ℝ) • (-y1), ?_, rfl⟩
    exact hE_conv hy2.2 (hE_symm y1 hy1.2) (by norm_num) (by norm_num) (by norm_num)
  · change a + (2 * s) • ((1 / 2 : ℝ) • y2 + (1 / 2 : ℝ) • (-y1)) = x
    have hhalf : (2 * s) • ((1 / 2 : ℝ) • y2 + (1 / 2 : ℝ) • (-y1)) = s • y2 - s • y1 := by
      rw [smul_add, smul_smul, smul_smul, smul_neg]
      have hc : 2 * s * (1 / 2 : ℝ) = s := by ring
      rw [hc, sub_eq_add_neg]
    rw [hhalf, ← add_sub_assoc, heq, add_sub_cancel_right]

/--
**Convex Ruzsa Packing Volume Bound on `Fin n → ℝ`**:
For any convex measurable set `B ⊆ (Fin n → ℝ)`, measurable set `E ⊆ (Fin n → ℝ)`, `s > 0`,
and finite set `F` of points in `B` whose translates `{a} + s • (B ∩ E)` (`a ∈ F`) are pairwise
disjoint,
`(F.card : ENNReal) * volume (s • (B ∩ E)) ≤ volume ((1 + s) • B)`.
-/
theorem convex_ruzsa_packing_volume_le
    {n : ℕ} {B E : Set (Fin n → ℝ)}
    (hB_conv : Convex ℝ B) (hB_meas : MeasurableSet B) (hE_meas : MeasurableSet E)
    {s : ℝ} (hs : 0 < s)
    (F : Finset (Fin n → ℝ))
    (hFB : ∀ a ∈ F, a ∈ B)
    (hdisj : (F : Set (Fin n → ℝ)).PairwiseDisjoint
      (fun a => ({a} : Set (Fin n → ℝ)) + s • (B ∩ E))) :
    (F.card : ENNReal) * volume (s • (B ∩ E)) ≤ volume ((1 + s) • B) := by
  let U : Set (Fin n → ℝ) := s • (B ∩ E)
  let S : (Fin n → ℝ) → Set (Fin n → ℝ) := fun a => ({a} : Set (Fin n → ℝ)) + U
  have hne : s ≠ 0 := ne_of_gt hs
  have hU_pre : U = (fun z : Fin n → ℝ => s⁻¹ • z) ⁻¹' (B ∩ E) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [inv_smul_smul₀ hne] using hy
    · intro hz
      exact ⟨s⁻¹ • z, hz, smul_inv_smul₀ hne z⟩
  have hU_meas : MeasurableSet U := by
    rw [hU_pre]
    exact (continuous_const_smul s⁻¹).measurable (hB_meas.inter hE_meas)
  have hS_pre : ∀ a : Fin n → ℝ, S a = (fun z => -a + z) ⁻¹' U := by
    intro a
    ext z
    constructor
    · rintro ⟨x, hx, u, hu, rfl⟩
      rw [mem_singleton_iff] at hx
      rw [hx]
      simpa using hu
    · intro hz
      exact ⟨a, mem_singleton a, -a + z, hz, by abel_nf⟩
  have hS_meas : ∀ a ∈ F, MeasurableSet (S a) := by
    intro a _
    rw [hS_pre a]
    exact (continuous_const.add continuous_id).measurable hU_meas
  have hS_vol : ∀ a : Fin n → ℝ, volume (S a) = volume U := by
    intro a
    rw [hS_pre a]
    exact measure_preimage_add volume (-a) U
  have hsub : (⋃ a ∈ F, S a) ⊆ (1 + s) • B := by
    refine iUnion₂_subset fun a ha => ?_
    exact translate_smul_inter_subset_one_add_smul hB_conv hs (hFB a ha)
  calc
    (F.card : ENNReal) * volume U
        = ∑ a ∈ F, volume (S a) := by
            simp [hS_vol]
    _ = volume (⋃ a ∈ F, S a) :=
          (measure_biUnion_finset hdisj hS_meas).symm
    _ ≤ volume ((1 + s) • B) := measure_mono hsub

end ConvexRuzsaPacking

end TruthMines.ReverseBrunnMinkowski
