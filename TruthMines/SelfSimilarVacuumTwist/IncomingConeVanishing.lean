import TruthMines.SelfSimilarVacuumTwist.FiniteEpsObstruction
import TruthMines.SelfSimilarVacuumTwist.LinearizedDoubleNullIdentities

/-!
# Non-Perturbative Incoming-Cone `1`-Jet Vanishing and Higher-Derivative Quadratic Remainder Bounds

This module bridges Shlapentokh-Rothman's finite-`ε` `v`-shift double-null vacuum problem
(`IsVShiftDoubleNullVacuumMetric`, `HasIncomingFGQuadrupoleData`, `HasOutgoingFGGeometry`,
`BoundedCkWithinOnUnitSlice 7`) to the linearized double-null PDE identities on
`UnitRadiusDoubleConeSlice` (`W₁ = {r = 1, -1 ≤ t ≤ 1}`):

1. **Arbitrary-Order Intrinsic `C^k(W₁)` Norm Algebra**:
   Defines `iteratedPDWithin`, `BoundedCkWithinOnUnitSlice`, and `BoundedCkWithinRec`, establishing
   inductive Leibniz product bounds, non-vanishing reciprocal bounds, and compactness bounds on `W₁`.
2. **Radial Ray Constancy and Universal `O(B²)` Higher-Derivative Remainder Bounds**:
   Proves `eq_of_isZeroHomogOnCone_smul`, exact `IsVShiftDoubleNullLinearPerturbation` structure for
   `g - η` and `R = g - (η + ε • fgVDNLinearWave)`, and universal `C^7(W₁)` / `C^5(W₁)` `O(B²)`
   bounds on `dnQvv R` and `linearizedRicciWithin SelfSimilarDoubleCone R`.
3. **Non-Perturbative Outgoing Shift Vanishing and Incoming-Cone `1`-Jet Vanishing**:
   Proves directly from `Ric(g) = 0`, homothetic self-similarity, and the double-null gauge / cone
   conditions—without any smallness assumption—that `g = η` (`R = 0`) and `∂^W_σ R_{μν} = 0`
   everywhere on `IncomingNullCone`, while `dnShift R i = 0` and `dnQvv R = 0` on `OutgoingNullCone`.
-/

set_option autoImplicit false

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

/-! ## Part 1: Arbitrary-Order Intrinsic `C^k(W₁)` Norm Algebra -/

/-- Iterated domain-intrinsic partial derivative `(∂^W_{I₁} ⋯ ∂^W_{I_m} f)(x)` along a multi-index
`I : List (Fin 4)` on `SelfSimilarDoubleCone`. -/
noncomputable def iteratedPDWithin : List (Fin 4) → (Spacetime4 → ℝ) → Spacetime4 → ℝ
  | [], f => f
  | α :: I, f => partialDerivWithin SelfSimilarDoubleCone (iteratedPDWithin I f) α

@[simp] theorem iteratedPDWithin_nil (f : Spacetime4 → ℝ) :
    iteratedPDWithin [] f = f := rfl

@[simp] theorem iteratedPDWithin_cons (α : Fin 4) (I : List (Fin 4)) (f : Spacetime4 → ℝ) :
    iteratedPDWithin (α :: I) f =
      partialDerivWithin SelfSimilarDoubleCone (iteratedPDWithin I f) α := rfl

theorem iteratedPDWithin_append_singleton (I : List (Fin 4)) (α : Fin 4) (f : Spacetime4 → ℝ) :
    iteratedPDWithin (I ++ [α]) f =
      iteratedPDWithin I (partialDerivWithin SelfSimilarDoubleCone f α) := by
  induction I with
  | nil => rfl
  | cons β J ih => simp [ih]

/-- Domain-intrinsic `C^k` sup-norm bound on `UnitRadiusDoubleConeSlice` (`W₁`) for a `(0, 2)`
tensor field `M` on `SelfSimilarDoubleCone`: every iterated intrinsic partial derivative of order
`≤ k` is bounded by `B` everywhere on `UnitRadiusDoubleConeSlice`. -/
def BoundedCkWithinOnUnitSlice (k : ℕ) (M : Spacetime4 → MetricTensor4) (B : ℝ) : Prop :=
  ∀ x ∈ UnitRadiusDoubleConeSlice, ∀ μ ν : Fin 4, ∀ I : List (Fin 4), I.length ≤ k →
    |iteratedPDWithin I (fun y => M y μ ν) x| ≤ B

theorem boundedCkWithinOnUnitSlice_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {M : Spacetime4 → MetricTensor4} {B : ℝ}
    (hM : BoundedCkWithinOnUnitSlice k₂ M B) :
    BoundedCkWithinOnUnitSlice k₁ M B :=
  fun x hx μ ν I hlen => hM x hx μ ν I (le_trans hlen hk)

theorem boundedCkWithinOnUnitSlice_mono_bound {k : ℕ}
    {M : Spacetime4 → MetricTensor4} {B₁ B₂ : ℝ}
    (hM : BoundedCkWithinOnUnitSlice k M B₁) (hB : B₁ ≤ B₂) :
    BoundedCkWithinOnUnitSlice k M B₂ :=
  fun x hx μ ν I hlen => le_trans (hM x hx μ ν I hlen) hB

/-- Exact equivalence between `BoundedCkWithinOnUnitSlice 2` and `BoundedC2WithinOnUnitSlice`. -/
theorem boundedCkWithinOnUnitSlice_two_iff (M : Spacetime4 → MetricTensor4) (B : ℝ) :
    BoundedCkWithinOnUnitSlice 2 M B ↔ BoundedC2WithinOnUnitSlice M B := by
  constructor
  · intro h x hx μ ν
    refine ⟨h x hx μ ν [] (by simp), fun α => h x hx μ ν [α] (by simp),
      fun α β => h x hx μ ν [β, α] (by simp)⟩
  · intro h x hx μ ν I hlen
    rcases h x hx μ ν with ⟨h0, h1, h2⟩
    match I with
    | [] => exact h0
    | [α] => exact h1 α
    | [β, α] => exact h2 α β
    | _ :: _ :: _ :: _ => simp at hlen

/-- Structural `C^k` regularity-and-bound bundle on `SelfSimilarDoubleCone` / `W₁`, enabling
clean `k`-induction for Leibniz product and reciprocal estimates. -/
def BoundedCkWithinRec : ℕ → (Spacetime4 → ℝ) → ℝ → Prop
  | 0, f, B =>
      ContDiffOn ℝ (0 : WithTop ℕ∞) f SelfSimilarDoubleCone ∧
      ∀ x ∈ UnitRadiusDoubleConeSlice, |f x| ≤ B
  | k + 1, f, B =>
      ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f SelfSimilarDoubleCone ∧
      (∀ x ∈ UnitRadiusDoubleConeSlice, |f x| ≤ B) ∧
      ∀ α : Fin 4, BoundedCkWithinRec k (partialDerivWithin SelfSimilarDoubleCone f α) B

theorem BoundedCkWithinRec.contDiffOn {k : ℕ} {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec k f B) :
    ContDiffOn ℝ (k : WithTop ℕ∞) f SelfSimilarDoubleCone := by
  cases k with
  | zero => exact hf.1
  | succ _ => exact hf.1

theorem BoundedCkWithinRec.abs_le {k : ℕ} {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec k f B) {x : Spacetime4}
    (hx : x ∈ UnitRadiusDoubleConeSlice) :
    |f x| ≤ B := by
  cases k with
  | zero => exact hf.2 x hx
  | succ _ => exact hf.2.1 x hx

theorem BoundedCkWithinRec.nonneg {k : ℕ} {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec k f B) :
    0 ≤ B :=
  le_trans (abs_nonneg _) (hf.abs_le samplePoint_mem_unitRadiusDoubleConeSlice)

theorem BoundedCkWithinRec.pd {k : ℕ} {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec (k + 1) f B) (α : Fin 4) :
    BoundedCkWithinRec k (partialDerivWithin SelfSimilarDoubleCone f α) B :=
  hf.2.2 α

theorem BoundedCkWithinRec.mono {k : ℕ} {f : Spacetime4 → ℝ} {B₁ B₂ : ℝ}
    (hf : BoundedCkWithinRec k f B₁) (hB : B₁ ≤ B₂) :
    BoundedCkWithinRec k f B₂ := by
  induction k generalizing f with
  | zero => exact ⟨hf.1, fun x hx => le_trans (hf.2 x hx) hB⟩
  | succ n ih =>
      exact ⟨hf.1, fun x hx => le_trans (hf.2.1 x hx) hB, fun α => ih (hf.2.2 α)⟩

theorem BoundedCkWithinRec.of_succ {k : ℕ} {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec (k + 1) f B) :
    BoundedCkWithinRec k f B := by
  induction k generalizing f with
  | zero => exact ⟨hf.1.of_le (by norm_num), hf.2.1⟩
  | succ n ih =>
      exact ⟨hf.1.of_le (by norm_cast; omega), hf.2.1, fun α => ih (hf.2.2 α)⟩

theorem BoundedCkWithinRec.of_le {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec k₂ f B) :
    BoundedCkWithinRec k₁ f B := by
  induction hk with
  | refl => exact hf
  | @step m _ ih => exact ih hf.of_succ

theorem BoundedCkWithinRec.congr {k : ℕ} {f₁ f₂ : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec k f₁ B)
    (hEq : ∀ y ∈ SelfSimilarDoubleCone, f₁ y = f₂ y) :
    BoundedCkWithinRec k f₂ B := by
  induction k generalizing f₁ f₂ with
  | zero =>
      refine ⟨hf.1.congr fun y hy => (hEq y hy).symm, fun x hx => ?_⟩
      rw [← hEq x (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx)]
      exact hf.2 x hx
  | succ n ih =>
      refine ⟨hf.1.congr fun y hy => (hEq y hy).symm, fun x hx => ?_, fun α => ?_⟩
      · rw [← hEq x (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx)]
        exact hf.2.1 x hx
      · exact ih (hf.2.2 α) fun y hy => partialDerivWithin_cone_congr hEq hy α

theorem boundedCkWithinRec_of_iterated {k : ℕ} {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : ContDiffOn ℝ (k : WithTop ℕ∞) f SelfSimilarDoubleCone)
    (hI : ∀ x ∈ UnitRadiusDoubleConeSlice, ∀ I : List (Fin 4), I.length ≤ k →
      |iteratedPDWithin I f x| ≤ B) :
    BoundedCkWithinRec k f B := by
  induction k generalizing f with
  | zero => exact ⟨hf, fun x hx => hI x hx [] (by simp)⟩
  | succ n ih =>
      refine ⟨hf, fun x hx => hI x hx [] (by simp), fun α => ?_⟩
      refine ih (contDiffOn_partialDerivWithin_succ (n := n) hf α) fun x hx I hlen => ?_
      rw [← iteratedPDWithin_append_singleton]
      exact hI x hx (I ++ [α]) (by simp [hlen])

theorem BoundedCkWithinRec.abs_iteratedPDWithin_le {k : ℕ} {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec k f B) :
    ∀ x ∈ UnitRadiusDoubleConeSlice, ∀ I : List (Fin 4), I.length ≤ k →
      |iteratedPDWithin I f x| ≤ B := by
  induction k generalizing f with
  | zero =>
      intro x hx I hlen
      cases I with
      | nil => exact hf.2 x hx
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro x hx I hlen
      induction I using List.reverseRecOn with
      | nil => exact hf.2.1 x hx
      | append_singleton J α _ =>
          rw [iteratedPDWithin_append_singleton]
          exact ih (hf.2.2 α) x hx J (by simp at hlen; omega)

theorem BoundedCkWithinRec.const (k : ℕ) (c : ℝ) :
    BoundedCkWithinRec k (fun _ => c) |c| := by
  induction k generalizing c with
  | zero => exact ⟨contDiffOn_const, fun _ _ => le_rfl⟩
  | succ n ih =>
      refine ⟨contDiffOn_const, fun _ _ => le_rfl, fun α => ?_⟩
      have h0 : partialDerivWithin SelfSimilarDoubleCone (fun _ => c) α =
          fun _ => (0 : ℝ) := funext fun y => partialDerivWithin_const SelfSimilarDoubleCone c α y
      rw [h0]
      exact (ih 0).mono (by simp)

theorem BoundedCkWithinRec.add {k : ℕ} {f g : Spacetime4 → ℝ} {B₁ B₂ : ℝ}
    (hf : BoundedCkWithinRec k f B₁) (hg : BoundedCkWithinRec k g B₂) :
    BoundedCkWithinRec k (fun x => f x + g x) (B₁ + B₂) := by
  induction k generalizing f g with
  | zero =>
      refine ⟨hf.1.add hg.1, fun x hx => ?_⟩
      exact le_trans (abs_add_le _ _) (add_le_add (hf.2 x hx) (hg.2 x hx))
  | succ n ih =>
      have hf1 : ContDiffOn ℝ 1 f SelfSimilarDoubleCone :=
        hf.1.of_le (by norm_cast; omega)
      have hg1 : ContDiffOn ℝ 1 g SelfSimilarDoubleCone :=
        hg.1.of_le (by norm_cast; omega)
      refine ⟨hf.1.add hg.1, fun x hx => ?_, fun α => ?_⟩
      · exact le_trans (abs_add_le _ _) (add_le_add (hf.2.1 x hx) (hg.2.1 x hx))
      · exact (ih (hf.2.2 α) (hg.2.2 α)).congr fun y hy =>
          (partialDerivWithin_cone_add_fn hf1 hg1 α y hy).symm

theorem BoundedCkWithinRec.const_mul {k : ℕ} (c : ℝ) {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec k f B) :
    BoundedCkWithinRec k (fun x => c * f x) (|c| * B) := by
  induction k generalizing f with
  | zero =>
      refine ⟨contDiffOn_const.mul hf.1, fun x hx => ?_⟩
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf.2 x hx) (abs_nonneg c)
  | succ n ih =>
      have hf1 : ContDiffOn ℝ 1 f SelfSimilarDoubleCone :=
        hf.1.of_le (by norm_cast; omega)
      refine ⟨contDiffOn_const.mul hf.1, fun x hx => ?_, fun α => ?_⟩
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf.2.1 x hx) (abs_nonneg c)
      · refine (ih (hf.2.2 α)).congr fun y hy => ?_
        rw [partialDerivWithin_cone_mul_fn contDiffOn_const hf1 α y hy,
          partialDerivWithin_const, zero_mul, zero_add]

theorem BoundedCkWithinRec.neg {k : ℕ} {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec k f B) :
    BoundedCkWithinRec k (fun x => -f x) B := by
  have h := hf.const_mul (-1 : ℝ)
  have heq : (fun x => (-1 : ℝ) * f x) = fun x => -f x := by funext x; ring
  rw [heq, abs_neg, abs_one, one_mul] at h
  exact h

theorem BoundedCkWithinRec.sub {k : ℕ} {f g : Spacetime4 → ℝ} {B₁ B₂ : ℝ}
    (hf : BoundedCkWithinRec k f B₁) (hg : BoundedCkWithinRec k g B₂) :
    BoundedCkWithinRec k (fun x => f x - g x) (B₁ + B₂) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem BoundedCkWithinRec.fin3_sum {k : ℕ} {F : Fin 3 → Spacetime4 → ℝ} {B : ℝ}
    (hF : ∀ i : Fin 3, BoundedCkWithinRec k (F i) B) :
    BoundedCkWithinRec k (fun x => ∑ i : Fin 3, F i x) (3 * B) := by
  have hB : 0 ≤ B := (hF 0).nonneg
  have heq : (fun x => ∑ i : Fin 3, F i x) =
      fun x => (F 0 x + F 1 x) + F 2 x := by
    funext x; rw [Fin.sum_univ_three]
  rw [heq]
  exact (((hF 0).add (hF 1)).add (hF 2)).mono (by linarith)

theorem BoundedCkWithinRec.fin4_sum {k : ℕ} {F : Fin 4 → Spacetime4 → ℝ} {B : ℝ}
    (hF : ∀ i : Fin 4, BoundedCkWithinRec k (F i) B) :
    BoundedCkWithinRec k (fun x => ∑ i : Fin 4, F i x) (4 * B) := by
  have hB : 0 ≤ B := (hF 0).nonneg
  have heq : (fun x => ∑ i : Fin 4, F i x) =
      fun x => ((F 0 x + F 1 x) + F 2 x) + F 3 x := by
    funext x; rw [Fin.sum_univ_four]
  rw [heq]
  exact ((((hF 0).add (hF 1)).add (hF 2)).add (hF 3)).mono (by linarith)

theorem BoundedCkWithinRec.mul {k : ℕ} {f g : Spacetime4 → ℝ} {B₁ B₂ : ℝ}
    (hf : BoundedCkWithinRec k f B₁) (hg : BoundedCkWithinRec k g B₂) :
    BoundedCkWithinRec k (fun x => f x * g x) (2 ^ k * B₁ * B₂) := by
  induction k generalizing f g with
  | zero =>
      have hB1 := hf.nonneg
      refine ⟨hf.1.mul hg.1, fun x hx => ?_⟩
      simp only [pow_zero, one_mul]
      rw [abs_mul]
      exact mul_le_mul (hf.2 x hx) (hg.2 x hx) (abs_nonneg _) hB1
  | succ n ih =>
      have hB1 := hf.nonneg
      have hB2 := hg.nonneg
      have hf1 : ContDiffOn ℝ 1 f SelfSimilarDoubleCone :=
        hf.1.of_le (by norm_cast; omega)
      have hg1 : ContDiffOn ℝ 1 g SelfSimilarDoubleCone :=
        hg.1.of_le (by norm_cast; omega)
      refine ⟨hf.1.mul hg.1, fun x hx => ?_, fun α => ?_⟩
      · rw [abs_mul]
        have h0 : |f x| * |g x| ≤ B₁ * B₂ :=
          mul_le_mul (hf.2.1 x hx) (hg.2.1 x hx) (abs_nonneg _) hB1
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
        calc |f x| * |g x| ≤ 1 * (B₁ * B₂) := by linarith
          _ ≤ 2 ^ (n + 1) * (B₁ * B₂) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg hB1 hB2)
          _ = 2 ^ (n + 1) * B₁ * B₂ := by ring
      · have hL := ih (hf.2.2 α) hg.of_succ
        have hR := ih hf.of_succ (hg.2.2 α)
        have hsum : BoundedCkWithinRec n
            (fun x => partialDerivWithin SelfSimilarDoubleCone f α x * g x +
              f x * partialDerivWithin SelfSimilarDoubleCone g α x)
            (2 ^ (n + 1) * B₁ * B₂) :=
          (hL.add hR).mono (by
            have heq : 2 ^ n * B₁ * B₂ + 2 ^ n * B₁ * B₂ = 2 ^ (n + 1) * B₁ * B₂ := by ring
            linarith)
        exact hsum.congr fun y hy => (partialDerivWithin_cone_mul_fn hf1 hg1 α y hy).symm

/-- Explicit recursive upper bound for the `C^k(W₁)` norm of `(f x)⁻¹` when `|f| ≥ c₀ > 0` on
`W₁` and `f` has `C^k(W₁)` bound `B`. -/
def invCkBound (c₀ B : ℝ) : ℕ → ℝ
  | 0 => c₀⁻¹
  | k + 1 => max c₀⁻¹ (2 ^ k * B * (2 ^ k * invCkBound c₀ B k ^ 2))

theorem invCkBound_pos {c₀ B : ℝ} (hc₀ : 0 < c₀) (k : ℕ) :
    0 < invCkBound c₀ B k := by
  cases k with
  | zero => exact inv_pos.mpr hc₀
  | succ n => exact lt_of_lt_of_le (inv_pos.mpr hc₀) (le_max_left _ _)

theorem partialDerivWithin_cone_inv_fn {f : Spacetime4 → ℝ}
    (hf : ContDiffOn ℝ 1 f SelfSimilarDoubleCone)
    (hne : ∀ y ∈ SelfSimilarDoubleCone, f y ≠ 0) (α : Fin 4) :
    ∀ y ∈ SelfSimilarDoubleCone,
      partialDerivWithin SelfSimilarDoubleCone (fun z => (f z)⁻¹) α y =
        -(partialDerivWithin SelfSimilarDoubleCone f α y) * ((f y)⁻¹ * (f y)⁻¹) := by
  intro y hy
  have hd : DifferentiableWithinAt ℝ f SelfSimilarDoubleCone y :=
    (hf y hy).differentiableWithinAt one_ne_zero
  have hcomp : HasFDerivWithinAt (fun z => (f z)⁻¹)
      ((-(f y ^ 2)⁻¹) • fderivWithin ℝ f SelfSimilarDoubleCone y) SelfSimilarDoubleCone y :=
    (hasDerivAt_inv (hne y hy)).comp_hasFDerivWithinAt y hd.hasFDerivWithinAt
  rw [partialDerivWithin, hcomp.fderivWithin (uniqueDiffOn_selfSimilarDoubleCone y hy),
    smul_apply, smul_eq_mul]
  change -(f y ^ 2)⁻¹ * partialDerivWithin SelfSimilarDoubleCone f α y = _
  field_simp [hne y hy]

theorem BoundedCkWithinRec.inv_of_abs_ge {k : ℕ} {f : Spacetime4 → ℝ} {c₀ B : ℝ}
    (hc₀ : 0 < c₀) (hf : BoundedCkWithinRec k f B)
    (hne : ∀ y ∈ SelfSimilarDoubleCone, f y ≠ 0)
    (hge : ∀ x ∈ UnitRadiusDoubleConeSlice, c₀ ≤ |f x|) :
    BoundedCkWithinRec k (fun y => (f y)⁻¹) (invCkBound c₀ B k) := by
  induction k generalizing f with
  | zero =>
      refine ⟨hf.1.inv hne, fun x hx => ?_⟩
      rw [abs_inv]
      exact inv_anti₀ hc₀ (hge x hx)
  | succ n ih =>
      have hf1 : ContDiffOn ℝ 1 f SelfSimilarDoubleCone :=
        hf.1.of_le (by norm_cast; omega)
      refine ⟨hf.1.inv hne, fun x hx => ?_, fun α => ?_⟩
      · rw [abs_inv]
        exact le_trans (inv_anti₀ hc₀ (hge x hx)) (le_max_left _ _)
      · have hinv_n : BoundedCkWithinRec n (fun y => (f y)⁻¹) (invCkBound c₀ B n) :=
          ih hf.of_succ hne hge
        have hsq : BoundedCkWithinRec n (fun y => (f y)⁻¹ * (f y)⁻¹)
            (2 ^ n * invCkBound c₀ B n ^ 2) := by
          simpa [sq, mul_assoc] using hinv_n.mul hinv_n
        have hprod : BoundedCkWithinRec n
            (fun y => -(partialDerivWithin SelfSimilarDoubleCone f α y) * ((f y)⁻¹ * (f y)⁻¹))
            (2 ^ n * B * (2 ^ n * invCkBound c₀ B n ^ 2)) :=
          (hf.2.2 α).neg.mul hsq
        exact (hprod.mono (le_max_right _ _)).congr
          (fun y hy => (partialDerivWithin_cone_inv_fn hf1 hne α y hy).symm)

/-- Compactness of `UnitRadiusDoubleConeSlice` yields an automatic `BoundedCkWithinRec k f M`
bound (`1 ≤ M`) for every `C^k` function `f` on `SelfSimilarDoubleCone`. -/
theorem exists_boundedCkWithinRec_of_contDiffOn (k : ℕ) {f : Spacetime4 → ℝ}
    (hf : ContDiffOn ℝ (k : WithTop ℕ∞) f SelfSimilarDoubleCone) :
    ∃ M : ℝ, 1 ≤ M ∧ BoundedCkWithinRec k f M := by
  induction k generalizing f with
  | zero =>
      have hcont : ContinuousOn (fun x => |f x|) UnitRadiusDoubleConeSlice :=
        continuous_abs.comp_continuousOn
          (hf.continuousOn.mono fun _ hx => unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx)
      obtain ⟨M₀, hM₀⟩ := isCompact_unitRadiusDoubleConeSlice.exists_bound_of_continuousOn hcont
      let M : ℝ := max 1 M₀
      refine ⟨M, le_max_left _ _, ⟨hf, fun x hx => ?_⟩⟩
      have h := hM₀ x hx
      rw [Real.norm_eq_abs, abs_abs] at h
      exact le_trans h (le_max_right _ _)
  | succ n ih =>
      have hcont : ContinuousOn (fun x => |f x|) UnitRadiusDoubleConeSlice :=
        continuous_abs.comp_continuousOn
          (hf.continuousOn.mono fun _ hx => unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx)
      obtain ⟨M₀, hM₀⟩ := isCompact_unitRadiusDoubleConeSlice.exists_bound_of_continuousOn hcont
      obtain ⟨M_0, h1_0, hb_0⟩ := ih (contDiffOn_partialDerivWithin_succ (n := n) hf 0)
      obtain ⟨M_1, h1_1, hb_1⟩ := ih (contDiffOn_partialDerivWithin_succ (n := n) hf 1)
      obtain ⟨M_2, h1_2, hb_2⟩ := ih (contDiffOn_partialDerivWithin_succ (n := n) hf 2)
      obtain ⟨M_3, h1_3, hb_3⟩ := ih (contDiffOn_partialDerivWithin_succ (n := n) hf 3)
      let M : ℝ := max 1 M₀ + M_0 + M_1 + M_2 + M_3
      have h0_nn : 0 ≤ M_0 := by linarith
      have h1_nn : 0 ≤ M_1 := by linarith
      have h2_nn : 0 ≤ M_2 := by linarith
      have h3_nn : 0 ≤ M_3 := by linarith
      refine ⟨M, by dsimp [M]; linarith [le_max_left (1 : ℝ) M₀], ⟨hf, fun x hx => ?_, fun α => ?_⟩⟩
      · have h := hM₀ x hx
        rw [Real.norm_eq_abs, abs_abs] at h
        have hm : |f x| ≤ max 1 M₀ := le_trans h (le_max_right _ _)
        dsimp [M]; linarith
      · fin_cases α
        · exact hb_0.mono (by dsimp [M]; linarith [le_max_left (1 : ℝ) M₀])
        · exact hb_1.mono (by dsimp [M]; linarith [le_max_left (1 : ℝ) M₀])
        · exact hb_2.mono (by dsimp [M]; linarith [le_max_left (1 : ℝ) M₀])
        · exact hb_3.mono (by dsimp [M]; linarith [le_max_left (1 : ℝ) M₀])

/-! ## Part 2: `0`-Homogeneous Radial Ray Constancy, Perturbation Structure, and `O(B²)` Bounds -/

theorem smul_mem_selfSimilarDoubleCone {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone)
    {c : ℝ} (hc : 0 < c) :
    c • x ∈ SelfSimilarDoubleCone := by
  have hr2 : spatialRadiusSq (c • x) = c ^ 2 * spatialRadiusSq x := by
    simp [spatialRadiusSq, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨by show 0 < spatialRadiusSq (c • x); rw [hr2]; exact mul_pos (sq_pos_of_pos hc) hx.1, ?_⟩
  change (c • x) 0 ^ 2 ≤ spatialRadiusSq (c • x)
  rw [hr2]
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [hx.2, sq_pos_of_pos hc]

theorem inv_spatialRadius_smul_mem_unitRadiusDoubleConeSlice {y : Spacetime4}
    (hy : y ∈ SelfSimilarDoubleCone) :
    (spatialRadius y)⁻¹ • y ∈ UnitRadiusDoubleConeSlice := by
  have hr_pos : 0 < spatialRadius y := Real.sqrt_pos.mpr hy.1
  have hr_sq : spatialRadius y ^ 2 = spatialRadiusSq y := Real.sq_sqrt (le_of_lt hy.1)
  have habs_le : |y 0| ≤ spatialRadius y :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by rw [hr_sq]; exact hy.2) (le_of_lt hr_pos))
  refine ⟨?_, ?_⟩
  · simp only [spatialRadiusSq, Pi.smul_apply, smul_eq_mul]
    calc ((spatialRadius y)⁻¹ * y 1) ^ 2 + ((spatialRadius y)⁻¹ * y 2) ^ 2 +
            ((spatialRadius y)⁻¹ * y 3) ^ 2
        = (spatialRadius y ^ 2)⁻¹ * spatialRadiusSq y := by unfold spatialRadiusSq; ring
      _ = 1 := by rw [hr_sq]; exact inv_mul_cancel₀ (ne_of_gt hy.1)
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr_pos]
    rw [inv_mul_le_iff₀ hr_pos, mul_one]
    exact habs_le

/-- Every `C¹` `0`-homogeneous function `F` on `SelfSimilarDoubleCone` is constant along positive
radial rays `c • x` (`c > 0`). -/
theorem eq_of_isZeroHomogOnCone_smul {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone)
    (hHom : IsZeroHomogOnCone F)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) {c : ℝ} (hc : 0 < c) :
    F (c • x) = F x := by
  let Lray : ℝ →L[ℝ] Spacetime4 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x
  have hmaps : Set.MapsTo Lray (Set.Ioi (0 : ℝ)) SelfSimilarDoubleCone :=
    fun τ hτ => smul_mem_selfSimilarDoubleCone hx hτ
  have hderiv0 : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt (F ∘ Lray) 0 τ := by
    intro τ hτ
    have hτ_pos : 0 < τ := hτ
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
    have hτx : Lray τ ∈ SelfSimilarDoubleCone := hmaps hτ
    have hdF : DifferentiableWithinAt ℝ F SelfSimilarDoubleCone (Lray τ) :=
      (hF (Lray τ) hτx).differentiableWithinAt one_ne_zero
    have hray : HasDerivWithinAt Lray x (Set.Ioi (0 : ℝ)) τ := by
      simpa [Lray] using Lray.hasDerivAt.hasDerivWithinAt
    have hcomp := (hdF.hasFDerivWithinAt.comp_hasDerivWithinAt τ hray hmaps).hasDerivAt
      (Ioi_mem_nhds hτ_pos)
    have hval : (fderivWithin ℝ F SelfSimilarDoubleCone (Lray τ)) x = 0 := by
      have hdecomp : x = ∑ α : Fin 4, (τ⁻¹ * (Lray τ α)) • Pi.single α (1 : ℝ) := by
        ext β
        simp [Lray, Pi.single_apply, inv_mul_cancel_left₀ hτ_ne]
      conv_lhs => arg 2; rw [hdecomp]
      rw [map_sum]
      have hsum : (∑ α : Fin 4,
          (fderivWithin ℝ F SelfSimilarDoubleCone (Lray τ))
            ((τ⁻¹ * Lray τ α) • Pi.single α (1 : ℝ))) =
          τ⁻¹ * ∑ α : Fin 4, (Lray τ α) *
            partialDerivWithin SelfSimilarDoubleCone F α (Lray τ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul]
        unfold partialDerivWithin
        ring
      rw [hsum, hHom (Lray τ) hτx, mul_zero]
    exact hcomp.congr_deriv hval
  have hconv : Convex ℝ (Set.Ioi (0 : ℝ)) := convex_Ioi 0
  have hdiff : DifferentiableOn ℝ (F ∘ Lray) (Set.Ioi (0 : ℝ)) :=
    fun τ hτ => (hderiv0 τ hτ).differentiableAt.differentiableWithinAt
  have heq := hconv.is_const_of_fderivWithin_eq_zero hdiff
    (fun τ hτ => by
      ext
      have hd := (hderiv0 τ hτ).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (isOpen_Ioi.uniqueDiffOn τ hτ)
      rw [hd]; simp)
    hc (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
  simpa [Lray] using heq

theorem abs_le_on_cone_of_isZeroHomogOnCone {F : Spacetime4 → ℝ} {B : ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone)
    (hHom : IsZeroHomogOnCone F)
    (hSlice : ∀ x ∈ UnitRadiusDoubleConeSlice, |F x| ≤ B) :
    ∀ y ∈ SelfSimilarDoubleCone, |F y| ≤ B := by
  intro y hy
  have hr_pos : 0 < spatialRadius y := Real.sqrt_pos.mpr hy.1
  have hmem := inv_spatialRadius_smul_mem_unitRadiusDoubleConeSlice hy
  have hinv_pos : 0 < (spatialRadius y)⁻¹ := inv_pos.mpr hr_pos
  have heq := eq_of_isZeroHomogOnCone_smul hF hHom hy hinv_pos
  rw [← heq]
  exact hSlice _ hmem

theorem isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave (n : ℕ) :
    IsVShiftDoubleNullLinearPerturbation n fgVDNLinearWave where
  cn μ ν := fun x hx => (contDiffAt_fgVDNLinearWave_entry n μ ν hx.1).contDiffWithinAt
  symm x _ := fgVDNLinearWave_isSymm x
  homog _ hx := lieDerivMetricWithin_fgVDNLinearWave hx
  null_in x hx := by
    rw [bilinearEval_eq_dotProduct_mulVec, fgVDNLinearWave_mulVec_incomingNullGen hx.1,
      dotProduct_zero]
  orth_in x hx i := by
    rw [bilinearEval_symm (fgVDNLinearWave_isSymm x), bilinearEval_eq_dotProduct_mulVec,
      fgVDNLinearWave_mulVec_incomingNullGen hx.1, dotProduct_zero]

theorem isVShiftDoubleNullLinearPerturbation_sub_minkowski {n : ℕ} (hn : 1 ≤ n)
    {g : Spacetime4 → MetricTensor4}
    (hgCn : ∀ μ ν : Fin 4, ContDiffOn ℝ (n : WithTop ℕ∞) (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g) :
    IsVShiftDoubleNullLinearPerturbation n (fun x => g x - minkowskiMetric) where
  cn μ ν := (hgCn μ ν).sub contDiffOn_const
  symm x hx := (hg.1 x hx).1.1.sub minkowskiMetric_isSymm
  homog x hx := by
    have hlie_g := (hg.1 x hx).2.1
    ext μ ν
    rw [lieDerivMetricWithin_homotheticVec_apply _ (uniqueDiffOn_selfSimilarDoubleCone x hx)]
    have hg_apply := congrFun (congrFun hlie_g μ) ν
    rw [lieDerivMetricWithin_homotheticVec_apply _ (uniqueDiffOn_selfSimilarDoubleCone x hx)]
      at hg_apply
    have hg1 : ContDiffOn ℝ 1 (fun y => g y μ ν) SelfSimilarDoubleCone :=
      (hgCn μ ν).of_le (by norm_cast)
    have hpd : ∀ α : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone
          (fun y => (g y - minkowskiMetric) μ ν) α x =
          partialDerivWithin SelfSimilarDoubleCone (fun y => g y μ ν) α x := by
      intro α
      change partialDerivWithin SelfSimilarDoubleCone
        (fun y => g y μ ν - minkowskiMetric μ ν) α x = _
      rw [partialDerivWithin_cone_sub_fn hg1 contDiffOn_const α x hx,
        partialDerivWithin_const, sub_zero]
    have hsum_eq : (∑ α : Fin 4, x α *
          partialDerivWithin SelfSimilarDoubleCone (fun y => (g y - minkowskiMetric) μ ν) α x) =
        ∑ α : Fin 4, x α * partialDerivWithin SelfSimilarDoubleCone (fun y => g y μ ν) α x :=
      Finset.sum_congr rfl fun α _ => by rw [hpd α]
    rw [hsum_eq]
    have hsub_val : (g x - minkowskiMetric) μ ν = g x μ ν - minkowskiMetric μ ν := rfl
    have hsmul_g : ((2 : ℝ) • g x) μ ν = 2 * g x μ ν := by simp [Matrix.smul_apply, smul_eq_mul]
    have hsmul_k : ((2 : ℝ) • (g x - minkowskiMetric)) μ ν =
        2 * (g x μ ν - minkowskiMetric μ ν) := by simp [Matrix.smul_apply, smul_eq_mul]
    rw [hsmul_g] at hg_apply
    rw [hsub_val, hsmul_k]
    linarith
  null_in x hx := by
    have h1 := hg.2.1 x hx
    have h2 := bilinearEval_minkowski_incomingNullGen_self hx.1
    unfold bilinearEval at h1 h2 ⊢
    simp only [Matrix.sub_apply, Fin.sum_univ_four] at h1 h2 ⊢
    linarith
  orth_in x hx i := by
    have h1 := hg.2.2.1 x hx i
    have h2 := bilinearEval_minkowski_incoming_of_isSphereTangentVec
      (isSphereTangentVec_sphereProjVec i hx.1)
    unfold bilinearEval at h1 h2 ⊢
    simp only [Matrix.sub_apply, Fin.sum_univ_four] at h1 h2 ⊢
    linarith

theorem isVShiftDoubleNullLinearPerturbation_remainder {n : ℕ} (hn : 1 ≤ n)
    {g : Spacetime4 → MetricTensor4} (ε : ℝ)
    (hgCn : ∀ μ ν : Fin 4, ContDiffOn ℝ (n : WithTop ℕ∞) (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g) :
    IsVShiftDoubleNullLinearPerturbation n
      (fun x => g x - (minkowskiMetric + ε • fgVDNLinearWave x)) := by
  have hK := isVShiftDoubleNullLinearPerturbation_sub_minkowski hn hgCn hg
  have hF := isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    have hrew : (fun y => (g y - (minkowskiMetric + ε • fgVDNLinearWave y)) μ ν) =
        fun y => (g y - minkowskiMetric) μ ν - ε * fgVDNLinearWave y μ ν := by
      funext y; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hrew]
    exact (hK.cn μ ν).sub (contDiffOn_const.mul (hF.cn μ ν))
  · intro x hx
    ext μ ν
    have s1 := (hK.symm x hx).apply μ ν
    have s2 := (hF.symm x hx).apply μ ν
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] at s1 s2 ⊢
    linear_combination s1 - ε * s2
  · intro x hx
    ext μ ν
    rw [lieDerivMetricWithin_homotheticVec_apply _ (uniqueDiffOn_selfSimilarDoubleCone x hx)]
    have lk := congrFun (congrFun (hK.homog x hx) μ) ν
    have lf := congrFun (congrFun (hF.homog x hx) μ) ν
    rw [lieDerivMetricWithin_homotheticVec_apply _ (uniqueDiffOn_selfSimilarDoubleCone x hx)]
      at lk lf
    have hK1 : ContDiffOn ℝ 1 (fun y => (g y - minkowskiMetric) μ ν) SelfSimilarDoubleCone :=
      (hK.cn μ ν).of_le (by norm_cast)
    have hF1 : ContDiffOn ℝ 1 (fun y => fgVDNLinearWave y μ ν) SelfSimilarDoubleCone :=
      (hF.cn μ ν).of_le (by norm_cast)
    have hpd : ∀ α : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone
          (fun y => (g y - (minkowskiMetric + ε • fgVDNLinearWave y)) μ ν) α x =
          partialDerivWithin SelfSimilarDoubleCone (fun y => (g y - minkowskiMetric) μ ν) α x -
            ε * partialDerivWithin SelfSimilarDoubleCone (fun y => fgVDNLinearWave y μ ν) α x := by
      intro α
      have hrew : (fun y => (g y - (minkowskiMetric + ε • fgVDNLinearWave y)) μ ν) =
          fun y => (g y - minkowskiMetric) μ ν - ε * fgVDNLinearWave y μ ν := by
        funext y; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hrew, partialDerivWithin_cone_sub_fn hK1 (contDiffOn_const.mul hF1) α x hx,
        partialDerivWithin_cone_mul_fn contDiffOn_const hF1 α x hx,
        partialDerivWithin_const, zero_mul, zero_add]
    have hsum_eq : (∑ α : Fin 4, x α *
          partialDerivWithin SelfSimilarDoubleCone
            (fun y => (g y - (minkowskiMetric + ε • fgVDNLinearWave y)) μ ν) α x) =
        (∑ α : Fin 4, x α *
          partialDerivWithin SelfSimilarDoubleCone (fun y => (g y - minkowskiMetric) μ ν) α x) -
        ε * (∑ α : Fin 4, x α *
          partialDerivWithin SelfSimilarDoubleCone (fun y => fgVDNLinearWave y μ ν) α x) := by
      simp only [hpd, Fin.sum_univ_four]; ring
    rw [hsum_eq]
    have hsm_k : ((2 : ℝ) • (g x - minkowskiMetric)) μ ν =
        2 * (g x μ ν - minkowskiMetric μ ν) := by simp [Matrix.smul_apply, smul_eq_mul]
    have hsm_f : ((2 : ℝ) • fgVDNLinearWave x) μ ν = 2 * fgVDNLinearWave x μ ν := by
      simp [Matrix.smul_apply, smul_eq_mul]
    have hsm_r : ((2 : ℝ) • (g x - (minkowskiMetric + ε • fgVDNLinearWave x))) μ ν =
        2 * (g x μ ν - (minkowskiMetric μ ν + ε * fgVDNLinearWave x μ ν)) := by
      simp [Matrix.smul_apply, smul_eq_mul]
    have hval_k : (g x - minkowskiMetric) μ ν = g x μ ν - minkowskiMetric μ ν := rfl
    have hval_r : (g x - (minkowskiMetric + ε • fgVDNLinearWave x)) μ ν =
        g x μ ν - (minkowskiMetric μ ν + ε * fgVDNLinearWave x μ ν) := by
      simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hsm_k, hval_k] at lk
    rw [hsm_f] at lf
    rw [hsm_r, hval_r]
    linear_combination lk - ε * lf
  · intro x hx
    have h1 := hK.null_in x hx
    have h2 := hF.null_in x hx
    unfold bilinearEval at h1 h2 ⊢
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four] at h1 h2 ⊢
    linear_combination h1 - ε * h2
  · intro x hx i
    have h1 := hK.orth_in x hx i
    have h2 := hF.orth_in x hx i
    unfold bilinearEval at h1 h2 ⊢
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four] at h1 h2 ⊢
    linear_combination h1 - ε * h2

/-- Identical vanishing of `dnTrG fgVDNLinearWave` across `SpatialNonzero = {r > 0}`:
`fgAxialQuadrupoleWave` has purely radial spatial factor `fgWaveFactor1` (orthogonal to every
`sphereProjVec k`), while `fgVDNGaugeVec` is an axisymmetric azimuthal rotation field with
zero spherical divergence. -/
theorem dnTrG_fgVDNLinearWave_eq_zero {x : Spacetime4} (hx : x ∈ SpatialNonzero) :
    dnTrG fgVDNLinearWave x = 0 := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  have hr2_ne : spatialRadiusSq x ≠ 0 := ne_of_gt hx
  have htr_id : ∀ (M : MetricTensor4), M.IsSymm →
      (∑ k : Fin 3, bilinearEval M (sphereProjVec k x) (sphereProjVec k x)) =
        (M 1 1 + M 2 2 + M 3 3) -
          (x 1 ^ 2 * M 1 1 + x 2 ^ 2 * M 2 2 + x 3 ^ 2 * M 3 3 +
            2 * x 1 * x 2 * M 1 2 + 2 * x 1 * x 3 * M 1 3 + 2 * x 2 * x 3 * M 2 3) /
            spatialRadiusSq x := by
    intro M hSymm
    have h21 := hSymm.apply 2 1
    have h31 := hSymm.apply 3 1
    have h32 := hSymm.apply 3 2
    unfold bilinearEval
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, sphereProjVec,
      fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [h21, h31, h32]
    unfold spatialRadiusSq at hr2_ne ⊢
    field_simp [hr2_ne]
    ring
  change (∑ k : Fin 3, bilinearEval (fgVDNLinearWave x) (sphereProjVec k x) (sphereProjVec k x)) = 0
  rw [htr_id _ (fgVDNLinearWave_isSymm x)]
  simp only [fgVDNLinearWave, Matrix.add_apply, lieDerivMetric, Matrix.of_apply,
    partialDeriv_const, mul_zero, zero_add, Fin.sum_univ_four,
    partialDeriv_fgVDNGaugeVec_eq hx, partialDeriv_fgVShiftCartesianAngle_eq hx,
    fgAxialQuadrupoleWave, fgWaveFactor1, fgVShiftCartesianAngle,
    azimuthalKillingVec, minkowskiMetric]
  rw [show spatialRadiusSq x = spatialRadius x ^ 2 from (Real.sq_sqrt (le_of_lt hx)).symm]
  simp
  field_simp [hr_ne]
  ring

/-- Vanishing outgoing shift `fgVDNLinearWave(L_+, P_i) = 0` along `OutgoingNullCone = {r > 0, t = r}`
(4D Cartesian lift of `fgVDN_shiftPhi(0, v, θ) = 0`). -/
theorem fgVDNLinearWave_outgoing_shift_eq_zero {x : Spacetime4}
    (hx : x ∈ OutgoingNullCone) (i : Fin 3) :
    bilinearEval (fgVDNLinearWave x) (outgoingNullGen x) (sphereProjVec i x) = 0 := by
  have hx_sp : x ∈ SpatialNonzero := hx.1
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx_sp
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  have hr2_eq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = spatialRadius x ^ 2 :=
    (Real.sq_sqrt (le_of_lt hx_sp)).symm
  unfold bilinearEval
  simp only [Fin.sum_univ_four,
    fgVDNLinearWave, Matrix.add_apply, lieDerivMetric, Matrix.of_apply,
    partialDeriv_const, mul_zero, zero_add,
    partialDeriv_fgVDNGaugeVec_eq hx_sp, partialDeriv_fgVShiftCartesianAngle_eq hx_sp,
    fgAxialQuadrupoleWave, fgWaveFactor1, fgVShiftCartesianAngle,
    azimuthalKillingVec, outgoingNullGen, minkowskiMetric]
  rw [show spatialRadiusSq x = spatialRadius x ^ 2 from (Real.sq_sqrt (le_of_lt hx_sp)).symm, hx.2]
  fin_cases i
  · simp [sphereProjVec, show spatialRadiusSq x = spatialRadius x ^ 2 from
      (Real.sq_sqrt (le_of_lt hx_sp)).symm]
    field_simp [hr_ne]
    linear_combination (4 * x 2 * x 3 * spatialRadius x ^ 2) * hr2_eq
  · simp [sphereProjVec, show spatialRadiusSq x = spatialRadius x ^ 2 from
      (Real.sq_sqrt (le_of_lt hx_sp)).symm]
    field_simp [hr_ne]
    linear_combination (-4 * x 1 * x 3 * spatialRadius x ^ 2) * hr2_eq
  · simp [sphereProjVec, show spatialRadiusSq x = spatialRadius x ^ 2 from
      (Real.sq_sqrt (le_of_lt hx_sp)).symm]
    field_simp [hr_ne]
    ring

/-- Explicit eikonal sphere-tangent vector `Y_g(x) = ∑_{j : Fin 3} ((g x)⁻¹ *ᵥ du)_j.succ • P_j(x)`
realizing `eikonal_null_frame_identity` as a smooth algebraic expression in `(g x)⁻¹`. -/
noncomputable def eikonalTangentVec (g : Spacetime4 → MetricTensor4) (x : Spacetime4) :
    Spacetime4 :=
  ∑ j : Fin 3, (((g x)⁻¹.mulVec (duCovec x)) j.succ) • sphereProjVec j x

theorem dnQvv_eq_eikonalTangentVec {g : Spacetime4 → MetricTensor4}
    (hg : IsVShiftDoubleNullVacuumMetric g) {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone) :
    dnQvv (fun y => g y - minkowskiMetric) x =
      bilinearEval (g x) (incomingNullGen x) (outgoingNullGen x) *
        ∑ i : Fin 3,
          eikonalTangentVec g x i.succ * dnShift (fun y => g y - minkowskiMetric) i x := by
  have hLor := (hg.1 x hx).1
  have hSymm := hLor.1
  have hLapse := hg.2.2.2.2 x hx
  have hLapse_ne : bilinearEval (g x) (incomingNullGen x) (outgoingNullGen x) ≠ 0 :=
    ne_of_lt hLapse
  have hUnit : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt hLor.2.1)
  have hGGinv : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (g x) hUnit
  let w : Spacetime4 := (g x)⁻¹.mulVec (duCovec x)
  have hGw : (g x).mulVec w = duCovec x := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec]
  have hbil_w : ∀ Z : Spacetime4, bilinearEval (g x) Z w = dotProduct (duCovec x) Z := by
    intro Z; rw [bilinearEval_eq_dotProduct_mulVec, hGw, dotProduct_comm]
  have hww : bilinearEval (g x) w w = 0 := by
    rw [hbil_w w]; dsimp [w]; rw [← bilinearEval_eq_dotProduct_mulVec]; exact hg.2.2.2.1 x hx
  let cm : ℝ := dotProduct (duCovec x) w
  let cp : ℝ := dotProduct (dvCovec x) w
  let Y : Spacetime4 := eikonalTangentVec g x
  have hY_tan : IsSphereTangentVec x Y :=
    isSphereTangentVec_fin3_sum fun j =>
      isSphereTangentVec_smul (w j.succ) (isSphereTangentVec_sphereProjVec j hx.1)
  have hw_eq : w = cm • incomingNullGen x + cp • outgoingNullGen x + Y :=
    spacetime4_eq_null_sphereProj_decomp hx.1 w
  have hLm_w : bilinearEval (g x) (incomingNullGen x) w = 1 := by
    rw [hbil_w, duCovec_dot_incomingNullGen hx.1]
  have hLp_w : bilinearEval (g x) (outgoingNullGen x) w = 0 := by
    rw [hbil_w, duCovec_dot_outgoingNullGen hx.1]
  have hY_w : bilinearEval (g x) Y w = 0 := by
    rw [hbil_w, duCovec_dot_of_isSphereTangentVec hY_tan]
  have hcm0 : cm = 0 := by
    have h0 : bilinearEval (g x) w w =
        cm * bilinearEval (g x) (incomingNullGen x) w +
          cp * bilinearEval (g x) (outgoingNullGen x) w + bilinearEval (g x) Y w := by
      conv_lhs => arg 2; rw [hw_eq]
      rw [bilinearEval_add_left, bilinearEval_add_left,
        bilinearEval_smul_left, bilinearEval_smul_left]
    rw [hww, hLm_w, hLp_w, hY_w] at h0; linarith
  have hw_red : w = cp • outgoingNullGen x + Y := by
    rw [hw_eq, hcm0, zero_smul, zero_add]
  have hLm_Y : bilinearEval (g x) (incomingNullGen x) Y = 0 := by
    dsimp [Y, eikonalTangentVec]
    rw [bilinearEval_fin3_sum_right]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [bilinearEval_smul_right, hg.2.2.1 x hx j, mul_zero]
  have hcp_mul : cp * bilinearEval (g x) (incomingNullGen x) (outgoingNullGen x) = 1 := by
    have h1 := hLm_w
    rw [hw_red, bilinearEval_add_right, bilinearEval_smul_right, hLm_Y, add_zero] at h1
    exact h1
  have hY_decomp : Y = ∑ i : Fin 3, Y i.succ • sphereProjVec i x :=
    spatial_sphereTangent_eq_sum_sphereProjVec hx.1 hY_tan
  have hLpY : bilinearEval (g x) (outgoingNullGen x) Y =
      ∑ i : Fin 3, Y i.succ * bilinearEval (g x) (outgoingNullGen x) (sphereProjVec i x) := by
    conv_lhs => arg 3; rw [hY_decomp]
    rw [bilinearEval_fin3_sum_right]
    refine Finset.sum_congr rfl fun i _ => by rw [bilinearEval_smul_right]
  have hLp0 := hLp_w
  rw [hw_red, bilinearEval_add_right, bilinearEval_smul_right, hLpY] at hLp0
  have hQ_g : bilinearEval (g x) (outgoingNullGen x) (outgoingNullGen x) =
      -bilinearEval (g x) (incomingNullGen x) (outgoingNullGen x) *
        ∑ i : Fin 3, Y i.succ * bilinearEval (g x) (outgoingNullGen x) (sphereProjVec i x) := by
    calc bilinearEval (g x) (outgoingNullGen x) (outgoingNullGen x)
        = (cp * bilinearEval (g x) (incomingNullGen x) (outgoingNullGen x)) *
            bilinearEval (g x) (outgoingNullGen x) (outgoingNullGen x) := by
            rw [hcp_mul, one_mul]
      _ = bilinearEval (g x) (incomingNullGen x) (outgoingNullGen x) *
            (cp * bilinearEval (g x) (outgoingNullGen x) (outgoingNullGen x)) := by ring
      _ = -bilinearEval (g x) (incomingNullGen x) (outgoingNullGen x) *
            ∑ i : Fin 3, Y i.succ * bilinearEval (g x) (outgoingNullGen x) (sphereProjVec i x) := by
            have h2 : cp * bilinearEval (g x) (outgoingNullGen x) (outgoingNullGen x) =
                -∑ i : Fin 3, Y i.succ *
                  bilinearEval (g x) (outgoingNullGen x) (sphereProjVec i x) := by linarith
            rw [h2]; ring
  have hQ_sub : dnQvv (fun y => g y - minkowskiMetric) x =
      bilinearEval (g x) (outgoingNullGen x) (outgoingNullGen x) := by
    unfold dnQvv
    have hm0 := bilinearEval_minkowski_outgoingNullGen_self hx.1
    unfold bilinearEval at hm0 ⊢
    simp only [Matrix.sub_apply, Fin.sum_univ_four] at hm0 ⊢
    linarith
  have hS_sub : ∀ i : Fin 3,
      dnShift (fun y => g y - minkowskiMetric) i x =
        -bilinearEval (g x) (outgoingNullGen x) (sphereProjVec i x) := by
    intro i
    unfold dnShift
    have hm0 := bilinearEval_minkowski_outgoing_of_isSphereTangentVec
      (isSphereTangentVec_sphereProjVec i hx.1)
    unfold bilinearEval at hm0 ⊢
    simp only [Matrix.sub_apply, Fin.sum_univ_four] at hm0 ⊢
    linarith
  rw [hQ_sub, hQ_g]
  simp only [hS_sub]
  dsimp [Y]
  simp only [Fin.sum_univ_three]
  ring

theorem eikonalTangentVec_eq_sub_minkowski {g : Spacetime4 → MetricTensor4}
    {x : Spacetime4} (hx : x ∈ SpatialNonzero) (i : Fin 3) :
    eikonalTangentVec g x i.succ =
      ∑ j : Fin 3,
        (∑ ν : Fin 4, ((g x)⁻¹ j.succ ν - minkowskiMetric j.succ ν) * duCovec x ν) *
          sphereProjVec j x i.succ := by
  have hr2_ne : spatialRadiusSq x ≠ 0 := ne_of_gt hx
  have hrad0 : ∑ j : Fin 3,
      (∑ ν : Fin 4, minkowskiMetric j.succ ν * duCovec x ν) * sphereProjVec j x i.succ = 0 := by
    have hm11 : minkowskiMetric 1 1 = 1 := rfl
    have hm22 : minkowskiMetric 2 2 = 1 := rfl
    have hm33 : minkowskiMetric 3 3 = 1 := rfl
    have hmoff : ∀ a b : Fin 4, a ≠ b → minkowskiMetric a b = 0 :=
      fun _ _ hne => Matrix.diagonal_apply_ne _ hne
    fin_cases i <;>
      (simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two, Fin.sum_univ_three, Fin.sum_univ_four,
         duCovec, sphereProjVec, fin3_succ_zero, fin3_succ_one, fin3_succ_two,
         fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
         Fin.isValue, Fin.reduceEq, ↓reduceIte]
       rw [hm11, hm22, hm33,
         hmoff 1 0 (by decide), hmoff 1 2 (by decide), hmoff 1 3 (by decide),
         hmoff 2 0 (by decide), hmoff 2 1 (by decide), hmoff 2 3 (by decide),
         hmoff 3 0 (by decide), hmoff 3 1 (by decide), hmoff 3 2 (by decide)]
       unfold spatialRadiusSq at hr2_ne ⊢
       field_simp [hr2_ne]
       ring)
  unfold eikonalTangentVec
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  calc (∑ j : Fin 3, (∑ ν : Fin 4, (g x)⁻¹ j.succ ν * duCovec x ν) * sphereProjVec j x i.succ)
      = (∑ j : Fin 3,
          (∑ ν : Fin 4, ((g x)⁻¹ j.succ ν - minkowskiMetric j.succ ν) * duCovec x ν) *
            sphereProjVec j x i.succ) +
        (∑ j : Fin 3,
          (∑ ν : Fin 4, minkowskiMetric j.succ ν * duCovec x ν) *
            sphereProjVec j x i.succ) := by
        simp only [Fin.sum_univ_three, Fin.sum_univ_four]; ring
    _ = _ := by rw [hrad0, add_zero]

/-- **Universal Higher-Derivative Quadratic Remainder Bounds (`C^7` on `dnQvv R`, `C^5` on `DRic(R)`)**:
there exists a universal constant `C_nl ≥ 1` (independent of `g`, `ε`, and `B`) such that whenever
`g` is `C^7` on `SelfSimilarDoubleCone`, satisfies `IsVShiftDoubleNullVacuumMetric g`, and
`BoundedCkWithinOnUnitSlice 7 (fun x => g x - minkowskiMetric) B` with `B ≤ 1 / 16`, the remainder
`R = fun x => g x - (minkowskiMetric + ε • fgVDNLinearWave x)` satisfies
`BoundedCkWithinRec 7 (dnQvv R) (C_nl * B ^ 2)` and
`∀ α β : Fin 4, BoundedCkWithinRec 5 (fun x => linearizedRicciWithin SelfSimilarDoubleCone R x α β) (C_nl * B ^ 2)`. -/
theorem exists_dnQvv_and_dric_quadratic_bounds :
    ∃ C_nl : ℝ, 1 ≤ C_nl ∧
      ∀ (g : Spacetime4 → MetricTensor4) (ε B : ℝ),
        (∀ μ ν : Fin 4, ContDiffOn ℝ 7 (fun y => g y μ ν) SelfSimilarDoubleCone) →
        IsVShiftDoubleNullVacuumMetric g →
        BoundedCkWithinOnUnitSlice 7 (fun x => g x - minkowskiMetric) B →
        B ≤ (1 / 16 : ℝ) →
        let R := fun x => g x - (minkowskiMetric + ε • fgVDNLinearWave x)
        BoundedCkWithinRec 7 (dnQvv R) (C_nl * B ^ 2) ∧
        (∀ α β : Fin 4,
          BoundedCkWithinRec 5
            (fun x => linearizedRicciWithin SelfSimilarDoubleCone R x α β)
            (C_nl * B ^ 2)) := by
  -- Precompute universal C^7 bounds on smooth frame fields on W₁:
  have hdu_c7 : ∀ ν : Fin 4, ContDiffOn ℝ 7 (fun x => duCovec x ν) SelfSimilarDoubleCone := by
    intro ν
    fin_cases ν
    · simp only [fin4_mk_zero, duCovec, fin4Select_zero]; exact contDiffOn_const
    · simp only [fin4_mk_one, duCovec, fin4Select_one]
      exact (contDiffOn_coord 7 1).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius 7))
        fun x hx => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hx.1))
    · simp only [fin4_mk_two, duCovec, fin4Select_two]
      exact (contDiffOn_coord 7 2).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius 7))
        fun x hx => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hx.1))
    · simp only [fin4_mk_three, duCovec, fin4Select_three]
      exact (contDiffOn_coord 7 3).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius 7))
        fun x hx => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hx.1))
  have hframe_sum_c7 : ∃ M_fr : ℝ, 1 ≤ M_fr ∧
      (∀ ν : Fin 4, BoundedCkWithinRec 7 (fun x => duCovec x ν) M_fr) ∧
      (∀ α : Fin 4, BoundedCkWithinRec 7 (fun x => incomingNullGen x α) M_fr) ∧
      (∀ α : Fin 4, BoundedCkWithinRec 7 (fun x => outgoingNullGen x α) M_fr) ∧
      (∀ i : Fin 3, ∀ α : Fin 4, BoundedCkWithinRec 7 (fun x => sphereProjVec i x α) M_fr) := by
    choose M_du h1_du hb_du using fun ν => exists_boundedCkWithinRec_of_contDiffOn 7 (hdu_c7 ν)
    choose M_in h1_in hb_in using fun α =>
      exists_boundedCkWithinRec_of_contDiffOn 7 (contDiffOn_incomingNullGen 7 α)
    choose M_out h1_out hb_out using fun α =>
      exists_boundedCkWithinRec_of_contDiffOn 7 (contDiffOn_outgoingNullGen 7 α)
    choose M_pr h1_pr hb_pr using fun (p : Fin 3 × Fin 4) =>
      exists_boundedCkWithinRec_of_contDiffOn 7 (contDiffOn_sphereProjVec 7 p.1 p.2)
    let M_fr : ℝ := 1 + (∑ ν, M_du ν) + (∑ α, M_in α) + (∑ α, M_out α) + (∑ p, M_pr p)
    have hnn_du : ∀ ν, 0 ≤ M_du ν := fun ν => by linarith [h1_du ν]
    have hnn_in : ∀ α, 0 ≤ M_in α := fun α => by linarith [h1_in α]
    have hnn_out : ∀ α, 0 ≤ M_out α := fun α => by linarith [h1_out α]
    have hnn_pr : ∀ p, 0 ≤ M_pr p := fun p => by linarith [h1_pr p]
    have hs_du : 0 ≤ ∑ ν, M_du ν := Finset.sum_nonneg fun ν _ => hnn_du ν
    have hs_in : 0 ≤ ∑ α, M_in α := Finset.sum_nonneg fun α _ => hnn_in α
    have hs_out : 0 ≤ ∑ α, M_out α := Finset.sum_nonneg fun α _ => hnn_out α
    have hs_pr : 0 ≤ ∑ p, M_pr p := Finset.sum_nonneg fun p _ => hnn_pr p
    refine ⟨M_fr, by dsimp [M_fr]; linarith, fun ν => ?_, fun α => ?_, fun α => ?_, fun i α => ?_⟩
    · exact (hb_du ν).mono (by
        have := Finset.single_le_sum (fun a _ => hnn_du a) (Finset.mem_univ ν)
        dsimp [M_fr]; linarith)
    · exact (hb_in α).mono (by
        have := Finset.single_le_sum (fun a _ => hnn_in a) (Finset.mem_univ α)
        dsimp [M_fr]; linarith)
    · exact (hb_out α).mono (by
        have := Finset.single_le_sum (fun a _ => hnn_out a) (Finset.mem_univ α)
        dsimp [M_fr]; linarith)
    · exact (hb_pr (i, α)).mono (by
        have := Finset.single_le_sum (fun a _ => hnn_pr a) (Finset.mem_univ (i, α))
        dsimp [M_fr]; linarith)
  obtain ⟨M_fr, hMfr_ge, hb_du, hb_in, hb_out, hb_pr⟩ := hframe_sum_c7
  -- Explicit universal constants for det, adjugate, inverse, eikonal Y, dnQvv, and DRic:
  let C_sub3 : ℝ := 6 * ((2 : ℝ) ^ 7 * ((2 : ℝ) ^ 7 * 2 * 2) * 2)
  let C_det : ℝ := 4 * ((2 : ℝ) ^ 7 * 2 * C_sub3)
  let C_det_inv : ℝ := invCkBound (1 / 8 : ℝ) C_det 7
  let C_inv : ℝ := (2 : ℝ) ^ 7 * C_det_inv * C_sub3
  let C_dA : ℝ := 4 * ((2 : ℝ) ^ 7 * C_inv)
  let C_Y : ℝ := 3 * ((2 : ℝ) ^ 7 * (4 * ((2 : ℝ) ^ 7 * C_dA * M_fr)) * M_fr)
  let C_S : ℝ := 16 * ((2 : ℝ) ^ 7 * ((2 : ℝ) ^ 7 * M_fr * M_fr))
  let C_L : ℝ := 16 * ((2 : ℝ) ^ 7 * ((2 : ℝ) ^ 7 * M_fr * 2) * M_fr)
  let C_qvv : ℝ := (2 : ℝ) ^ 7 * C_L * (3 * ((2 : ℝ) ^ 7 * C_Y * C_S))
  let C_Gamma : ℝ := 4 * ((2 : ℝ) ^ 6 * C_inv * (3 / 2 : ℝ))
  let C_dGamma : ℝ := 4 * ((2 : ℝ) ^ 6 * C_dA * (3 / 2 : ℝ))
  let C_ric : ℝ := 4 * (2 * C_dGamma + 4 * (2 * ((2 : ℝ) ^ 5 * C_Gamma * C_Gamma)))
  let C_nl : ℝ := max 1 (max C_qvv C_ric)
  refine ⟨C_nl, le_max_left _ _, ?_⟩
  intro g ε B hgC7 hg hKb7 hB_small
  dsimp only
  let K_g : Spacetime4 → MetricTensor4 := fun x => g x - minkowskiMetric
  let R : Spacetime4 → MetricTensor4 := fun x => g x - (minkowskiMetric + ε • fgVDNLinearWave x)
  have hB_nn : 0 ≤ B :=
    le_trans (abs_nonneg _)
      (hKb7 _ samplePoint_mem_unitRadiusDoubleConeSlice 0 0 [] (by simp))
  have hK_pert := isVShiftDoubleNullLinearPerturbation_sub_minkowski (by norm_num : 1 ≤ 7) hgC7 hg
  have hK_rec : ∀ μ ν : Fin 4, BoundedCkWithinRec 7 (fun y => K_g y μ ν) B :=
    fun μ ν => boundedCkWithinRec_of_iterated (hK_pert.cn μ ν)
      (fun x hx I hlen => hKb7 x hx μ ν I hlen)
  have hK_cone_le : ∀ y ∈ SelfSimilarDoubleCone, ∀ μ ν : Fin 4, |K_g y μ ν| ≤ B := by
    intro y hy μ ν
    exact abs_le_on_cone_of_isZeroHomogOnCone
      ((hK_pert.cn μ ν).of_le (by norm_num))
      (isZeroHomogOnCone_entry_of_perturbation hK_pert μ ν)
      (fun x hx => (hK_rec μ ν).abs_le hx) y hy
  have hmink_abs : ∀ μ ν : Fin 4, |minkowskiMetric μ ν| ≤ 1 := by
    intro μ ν; fin_cases μ <;> fin_cases ν <;> norm_num [minkowskiMetric]
  have hg_rec : ∀ μ ν : Fin 4, BoundedCkWithinRec 7 (fun y => g y μ ν) 2 := by
    intro μ ν
    have hrew : (fun y => g y μ ν) = fun y => minkowskiMetric μ ν + K_g y μ ν := by
      funext y; simp [K_g]
    rw [hrew]
    exact ((BoundedCkWithinRec.const 7 (minkowskiMetric μ ν)).add (hK_rec μ ν)).mono
      (by linarith [hmink_abs μ ν, hB_small])
  -- Bound 3x3 subdeterminants of g in C^7 by C_sub3:
  have hdet3_rec : ∀ (r_idx c_idx : Fin 3 → Fin 4),
      BoundedCkWithinRec 7 (fun y => (Matrix.of fun p q : Fin 3 => g y (r_idx p) (c_idx q)).det)
        C_sub3 := by
    intro r_idx c_idx
    have h3 : (fun y => (Matrix.of fun p q : Fin 3 => g y (r_idx p) (c_idx q)).det) =
        fun y =>
          (((g y (r_idx 0) (c_idx 0) * g y (r_idx 1) (c_idx 1)) * g y (r_idx 2) (c_idx 2) +
            (g y (r_idx 0) (c_idx 1) * g y (r_idx 1) (c_idx 2)) * g y (r_idx 2) (c_idx 0)) +
           (g y (r_idx 0) (c_idx 2) * g y (r_idx 1) (c_idx 0)) * g y (r_idx 2) (c_idx 1)) -
          (((g y (r_idx 0) (c_idx 2) * g y (r_idx 1) (c_idx 1)) * g y (r_idx 2) (c_idx 0) +
            (g y (r_idx 0) (c_idx 0) * g y (r_idx 1) (c_idx 2)) * g y (r_idx 2) (c_idx 1)) +
           (g y (r_idx 0) (c_idx 1) * g y (r_idx 1) (c_idx 0)) * g y (r_idx 2) (c_idx 2)) := by
      funext y; rw [Matrix.det_fin_three]; simp only [Matrix.of_apply]; ring
    rw [h3]
    have m3 : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : Fin 3),
        BoundedCkWithinRec 7
          (fun y => (g y (r_idx a₁) (c_idx b₁) * g y (r_idx a₂) (c_idx b₂)) *
            g y (r_idx a₃) (c_idx b₃))
          ((2 : ℝ) ^ 7 * ((2 : ℝ) ^ 7 * 2 * 2) * 2) :=
      fun a₁ b₁ a₂ b₂ a₃ b₃ =>
        ((hg_rec _ _).mul (hg_rec _ _)).mul (hg_rec _ _)
    exact ((((m3 0 0 1 1 2 2).add (m3 0 1 1 2 2 0)).add (m3 0 2 1 0 2 1)).sub
      (((m3 0 2 1 1 2 0).add (m3 0 0 1 2 2 1)).add (m3 0 1 1 0 2 2))).mono
      (by dsimp [C_sub3]; linarith)
  have hdet_rec : BoundedCkWithinRec 7 (fun y => (g y).det) C_det := by
    have h4 : (fun y => (g y).det) =
        fun y => ∑ j : Fin 4,
          (-1 : ℝ) ^ (j : ℕ) *
            (g y 0 j * (Matrix.of fun p q : Fin 3 => g y p.succ (j.succAbove q)).det) := by
      funext y; rw [Matrix.det_succ_row_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [Matrix.submatrix]
      ring
    rw [h4]
    refine (BoundedCkWithinRec.fin4_sum fun j => ?_).mono (le_rfl)
    have hsign : |(-1 : ℝ) ^ (j : ℕ)| = 1 := by simp
    have hm := ((hg_rec 0 j).mul (hdet3_rec Fin.succ j.succAbove)).const_mul ((-1 : ℝ) ^ (j : ℕ))
    rw [hsign, one_mul] at hm
    exact hm
  have hdet_le_cone : ∀ y ∈ SelfSimilarDoubleCone, (g y).det ≤ -(349 / 2048 : ℝ) := by
    intro y hy
    refine det_le_neg_of_maxDiff_le_one_eighth (g y) fun μ ν => ?_
    exact le_trans (hK_cone_le y hy μ ν) (by linarith)
  have hdet_ne : ∀ y ∈ SelfSimilarDoubleCone, (g y).det ≠ 0 :=
    fun y hy => ne_of_lt (lt_of_le_of_lt (hdet_le_cone y hy) (by norm_num))
  have hdet_ge_slice : ∀ x ∈ UnitRadiusDoubleConeSlice, (1 / 8 : ℝ) ≤ |(g x).det| := by
    intro x hx
    have hle := hdet_le_cone x (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx)
    rw [abs_of_neg (lt_of_le_of_lt hle (by norm_num))]
    linarith
  have hdet_inv_rec : BoundedCkWithinRec 7 (fun y => ((g y).det)⁻¹) C_det_inv :=
    hdet_rec.inv_of_abs_ge (by norm_num) hdet_ne hdet_ge_slice
  have hadj_rec : ∀ γ δ : Fin 4,
      BoundedCkWithinRec 7 (fun y => (g y).adjugate γ δ) C_sub3 := by
    intro γ δ
    have heq : (fun y => (g y).adjugate γ δ) =
        fun y => (-1 : ℝ) ^ ((δ : ℕ) + (γ : ℕ)) *
          (Matrix.of fun p q : Fin 3 => g y (δ.succAbove p) (γ.succAbove q)).det := by
      funext y
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      rfl
    rw [heq]
    have hm := (hdet3_rec δ.succAbove γ.succAbove).const_mul ((-1 : ℝ) ^ ((δ : ℕ) + (γ : ℕ)))
    have hsign : |(-1 : ℝ) ^ ((δ : ℕ) + (γ : ℕ))| = 1 := by simp
    rwa [hsign, one_mul] at hm
  have hinv_rec : ∀ γ δ : Fin 4,
      BoundedCkWithinRec 7 (fun y => (g y)⁻¹ γ δ) C_inv := by
    intro γ δ
    refine (hdet_inv_rec.mul (hadj_rec γ δ)).congr fun y _ => ?_
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  have hdA_rec : ∀ γ δ : Fin 4,
      BoundedCkWithinRec 7 (fun y => (g y)⁻¹ γ δ - minkowskiMetric γ δ) (C_dA * B) := by
    intro γ δ
    have hEq : ∀ y ∈ SelfSimilarDoubleCone,
        (g y)⁻¹ γ δ - minkowskiMetric γ δ =
          -minkowskiMetric δ δ * ∑ μ : Fin 4, (g y)⁻¹ γ μ * K_g y μ δ := by
      intro y hy
      have hUnit : IsUnit (g y).det := isUnit_iff_ne_zero.mpr (hdet_ne y hy)
      have hright : (g y)⁻¹ * (minkowskiMetric + K_g y) = 1 := by
        have hgy : minkowskiMetric + K_g y = g y := by ext a b; simp [K_g]
        rw [hgy]; exact Matrix.nonsing_inv_mul (g y) hUnit
      have h1 : (g y)⁻¹ * (minkowskiMetric + K_g y) * minkowskiMetric =
          (1 : MetricTensor4) * minkowskiMetric :=
        congrArg (· * minkowskiMetric) hright
      rw [Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc (g y)⁻¹ minkowskiMetric minkowskiMetric,
        minkowskiMetric_mul_self, Matrix.mul_one, Matrix.one_mul] at h1
      have hstep := congrFun (congrFun h1 γ) δ
      have hmink_r : ((g y)⁻¹ * K_g y * minkowskiMetric) γ δ =
          ((g y)⁻¹ * K_g y) γ δ * minkowskiMetric δ δ := by
        have hm0 : minkowskiMetric 0 0 = -1 := rfl
        have hm1 : minkowskiMetric 1 1 = 1 := rfl
        have hm2 : minkowskiMetric 2 2 = 1 := rfl
        have hm3 : minkowskiMetric 3 3 = 1 := rfl
        have hmoff : ∀ a b : Fin 4, a ≠ b → minkowskiMetric a b = 0 :=
          fun _ _ hne => Matrix.diagonal_apply_ne _ hne
        fin_cases δ <;>
          (simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
             Matrix.mul_apply, Fin.sum_univ_four]
           try rw [hm0]
           try rw [hm1]
           try rw [hm2]
           try rw [hm3]
           try rw [hmoff 1 0 (by decide), hmoff 2 0 (by decide), hmoff 3 0 (by decide)]
           try rw [hmoff 0 1 (by decide), hmoff 2 1 (by decide), hmoff 3 1 (by decide)]
           try rw [hmoff 0 2 (by decide), hmoff 1 2 (by decide), hmoff 3 2 (by decide)]
           try rw [hmoff 0 3 (by decide), hmoff 1 3 (by decide), hmoff 2 3 (by decide)]
           ring)
      simp only [Matrix.add_apply] at hstep
      rw [hmink_r, Matrix.mul_apply] at hstep
      linarith
    have hsum := BoundedCkWithinRec.fin4_sum fun μ => (hinv_rec γ μ).mul (hK_rec μ δ)
    have hcm := hsum.const_mul (-minkowskiMetric δ δ)
    have h1 : |-minkowskiMetric δ δ| * (4 * ((2 : ℝ) ^ 7 * C_inv * B)) ≤ C_dA * B := by
      rw [abs_neg]
      have hm := hmink_abs δ δ
      have hC_nn : 0 ≤ 4 * ((2 : ℝ) ^ 7 * C_inv * B) := by
        have := (hinv_rec γ 0).nonneg
        positivity
      calc |minkowskiMetric δ δ| * (4 * ((2 : ℝ) ^ 7 * C_inv * B))
          ≤ 1 * (4 * ((2 : ℝ) ^ 7 * C_inv * B)) := mul_le_mul_of_nonneg_right hm hC_nn
        _ = C_dA * B := by dsimp [C_dA]; ring
    exact (hcm.mono h1).congr fun y hy => (hEq y hy).symm
  -- Part A: Bound dnQvv R in C^7 by C_qvv * B^2 (hence C_nl * B^2):
  have hY_rec : ∀ i : Fin 3,
      BoundedCkWithinRec 7 (fun y => eikonalTangentVec g y i.succ) (C_Y * B) := by
    intro i
    have hsum := BoundedCkWithinRec.fin3_sum fun j =>
      (BoundedCkWithinRec.fin4_sum fun ν => (hdA_rec j.succ ν).mul (hb_du ν)).mul
        (hb_pr j i.succ)
    refine (hsum.mono (le_of_eq (by dsimp [C_Y]; ring))).congr fun y hy => ?_
    exact (eikonalTangentVec_eq_sub_minkowski hy.1 i).symm
  have hShift_rec : ∀ i : Fin 3,
      BoundedCkWithinRec 7 (dnShift K_g i) (C_S * B) := by
    intro i
    have hb : BoundedCkWithinRec 7
        (fun y => -∑ μ : Fin 4, ∑ ν : Fin 4,
          (outgoingNullGen y μ * outgoingNullGen y ν |> fun _ =>
            (outgoingNullGen y μ * sphereProjVec i y ν) * K_g y μ ν))
        (C_S * B) := by
      have hs := (BoundedCkWithinRec.fin4_sum fun μ =>
        BoundedCkWithinRec.fin4_sum fun ν =>
          ((hb_out μ).mul (hb_pr i ν)).mul (hK_rec μ ν)).neg
      exact hs.mono (le_of_eq (by dsimp [C_S]; ring))
    refine hb.congr fun y _ => ?_
    unfold dnShift bilinearEval
    simp only [Fin.sum_univ_four]
    ring
  have hLapse_rec : BoundedCkWithinRec 7
      (fun y => bilinearEval (g y) (incomingNullGen y) (outgoingNullGen y)) C_L := by
    have hs := BoundedCkWithinRec.fin4_sum fun μ =>
      BoundedCkWithinRec.fin4_sum fun ν =>
        ((hb_in μ).mul (hg_rec μ ν)).mul (hb_out ν)
    exact (hs.mono (le_of_eq (by dsimp [C_L]; ring))).congr fun y _ => rfl
  have hQvvK_rec : BoundedCkWithinRec 7 (dnQvv K_g) (C_qvv * B ^ 2) := by
    have hprod := hLapse_rec.mul
      (BoundedCkWithinRec.fin3_sum fun i => (hY_rec i).mul (hShift_rec i))
    refine (hprod.mono (le_of_eq (by dsimp [C_qvv]; ring))).congr fun y hy => ?_
    exact (dnQvv_eq_eikonalTangentVec hg hy).symm
  have hQvvR_eq : ∀ y ∈ SelfSimilarDoubleCone, dnQvv R y = dnQvv K_g y := by
    intro y hy
    unfold dnQvv
    have hfg0 := fgVDNLinearWave_quad_outgoingNullGen hy.1
    rw [← bilinearEval_eq_dotProduct_mulVec] at hfg0
    unfold bilinearEval at hfg0 ⊢
    have hR_val : ∀ a b : Fin 4, R y a b = K_g y a b - ε * fgVDNLinearWave y a b := by
      intro a b; dsimp only [R, K_g]
      simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp only [hR_val, Fin.sum_univ_four] at hfg0 ⊢
    linear_combination -ε * hfg0
  have hQvvR_rec : BoundedCkWithinRec 7 (dnQvv R) (C_nl * B ^ 2) :=
    (hQvvK_rec.congr fun y hy => (hQvvR_eq y hy).symm).mono
      (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left C_qvv C_ric) (le_max_right 1 _)) (sq_nonneg B))
  -- Part B: Bound linearizedRicciWithin SelfSimilarDoubleCone R in C^5 by C_ric * B^2:
  have hpre_rec : ∀ δ a b : Fin 4,
      BoundedCkWithinRec 6
        (fun y => preChristoffelWithin SelfSimilarDoubleCone K_g y δ a b) ((3 / 2 : ℝ) * B) := by
    intro δ a b
    have hs := ((((hK_rec δ b).pd a).add ((hK_rec δ a).pd b)).sub
      ((hK_rec a b).pd δ)).const_mul (1 / 2 : ℝ)
    exact (hs.mono (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)).congr
      fun _ _ => rfl
  have hg_pd_eq : ∀ μ ν σ : Fin 4, ∀ y ∈ SelfSimilarDoubleCone,
      partialDerivWithin SelfSimilarDoubleCone (fun z => g z μ ν) σ y =
        partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) σ y := by
    intro μ ν σ y hy
    have hrew : (fun z => g z μ ν) = fun z => minkowskiMetric μ ν + K_g z μ ν := by
      funext z; simp [K_g]
    rw [hrew, partialDerivWithin_cone_add_fn contDiffOn_const
      ((hK_pert.cn μ ν).of_le (by norm_num)) σ y hy,
      partialDerivWithin_const, zero_add]
  have hchr_eq : ∀ γ a b : Fin 4, ∀ y ∈ SelfSimilarDoubleCone,
      christoffelWithin SelfSimilarDoubleCone g y γ a b =
        ∑ δ : Fin 4, (g y)⁻¹ γ δ * preChristoffelWithin SelfSimilarDoubleCone K_g y δ a b := by
    intro γ a b y hy
    unfold christoffelWithin preChristoffelWithin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [hg_pd_eq δ b a y hy, hg_pd_eq δ a b y hy, hg_pd_eq a b δ y hy]
    ring
  have hGamma_rec : ∀ γ a b : Fin 4,
      BoundedCkWithinRec 6
        (fun y => christoffelWithin SelfSimilarDoubleCone g y γ a b) (C_Gamma * B) := by
    intro γ a b
    have hs := BoundedCkWithinRec.fin4_sum fun δ =>
      (hinv_rec γ δ).of_succ.mul (hpre_rec δ a b)
    exact (hs.mono (le_of_eq (by dsimp [C_Gamma]; ring))).congr
      fun y hy => (hchr_eq γ a b y hy).symm
  have hdGamma_rec : ∀ γ a b : Fin 4,
      BoundedCkWithinRec 6
        (fun y => christoffelWithin SelfSimilarDoubleCone g y γ a b -
          linearizedChristoffelWithin SelfSimilarDoubleCone K_g y γ a b)
        (C_dGamma * B ^ 2) := by
    intro γ a b
    have hs := BoundedCkWithinRec.fin4_sum fun δ =>
      (hdA_rec γ δ).of_succ.mul (hpre_rec δ a b)
    refine (hs.mono (le_of_eq (by dsimp [C_dGamma]; ring))).congr fun y hy => ?_
    rw [hchr_eq γ a b y hy]
    unfold linearizedChristoffelWithin preChristoffelWithin
    simp only [Fin.sum_univ_four]
    ring
  have hdricR_rec : ∀ α β : Fin 4,
      BoundedCkWithinRec 5
        (fun x => linearizedRicciWithin SelfSimilarDoubleCone R x α β)
        (C_nl * B ^ 2) := by
    intro α β
    have hF_c2 : ∀ μ ν : Fin 4,
        ContDiffOn ℝ 2 (fun y => (ε • fgVDNLinearWave y) μ ν) SelfSimilarDoubleCone :=
      fun μ ν => contDiffOn_const.mul ((isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 2).cn μ ν)
    have hK_c2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => K_g y μ ν) SelfSimilarDoubleCone :=
      fun μ ν => (hK_pert.cn μ ν).of_le (by norm_num)
    have hR_c2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => R y μ ν) SelfSimilarDoubleCone := by
      intro μ ν
      have hr : (fun y => R y μ ν) = fun y => K_g y μ ν - ε * fgVDNLinearWave y μ ν := by
        funext y; dsimp only [R, K_g]; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hr]; exact (hK_c2 μ ν).sub (hF_c2 μ ν)
    have hEq_dric : ∀ y ∈ SelfSimilarDoubleCone,
        linearizedRicciWithin SelfSimilarDoubleCone R y α β =
          -∑ γ : Fin 4,
            ((partialDerivWithin SelfSimilarDoubleCone
                (fun z => christoffelWithin SelfSimilarDoubleCone g z γ α β -
                  linearizedChristoffelWithin SelfSimilarDoubleCone K_g z γ α β) γ y -
              partialDerivWithin SelfSimilarDoubleCone
                (fun z => christoffelWithin SelfSimilarDoubleCone g z γ α γ -
                  linearizedChristoffelWithin SelfSimilarDoubleCone K_g z γ α γ) β y) +
            ∑ ρ : Fin 4,
              (christoffelWithin SelfSimilarDoubleCone g y γ γ ρ *
                  christoffelWithin SelfSimilarDoubleCone g y ρ α β -
                christoffelWithin SelfSimilarDoubleCone g y γ β ρ *
                  christoffelWithin SelfSimilarDoubleCone g y ρ α γ)) := by
      intro y hy
      -- First: DRic(K_g) = DRic(R) since K_g = R + ε • fgVDNLinearWave and DRic(fgVDNLinearWave) = 0
      have hKR : K_g = fun z => R z + ε • fgVDNLinearWave z := by
        funext z; ext μ ν
        dsimp only [K_g, R]
        simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hdric_K : linearizedRicciWithin SelfSimilarDoubleCone K_g y α β =
          linearizedRicciWithin SelfSimilarDoubleCone R y α β := by
        conv_lhs => rw [hKR]
        rw [linearizedRicciWithin_cone_add hR_c2 hF_c2 y hy α β,
          linearizedRicciWithin_cone_smul ε
            (isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 2).cn y hy α β,
          linearizedRicciWithin_fgVDNLinearWave_eq_zero hy,
          Matrix.zero_apply, mul_zero, add_zero]
      -- Second: Ric(g) y α β = 0
      have hric0 : ricciTensorWithin SelfSimilarDoubleCone g y α β = 0 := by
        rw [(hg.1 y hy).2.2]; rfl
      rw [← hdric_K]
      have hsub : linearizedRicciWithin SelfSimilarDoubleCone K_g y α β =
          -(ricciTensorWithin SelfSimilarDoubleCone g y α β -
            linearizedRicciWithin SelfSimilarDoubleCone K_g y α β) := by
        rw [hric0, zero_sub, neg_neg]
      rw [hsub]
      simp only [ricciTensorWithin, riemannTensorWithin, linearizedRicciWithin, Matrix.of_apply]
      have hchr_c1 : ∀ γ' a b : Fin 4,
          ContDiffOn ℝ 1 (fun z => christoffelWithin SelfSimilarDoubleCone g z γ' a b)
            SelfSimilarDoubleCone :=
        fun γ' a b => ((hGamma_rec γ' a b).contDiffOn).of_le (by norm_num)
      have hlchr_c1 : ∀ γ' a b : Fin 4,
          ContDiffOn ℝ 1 (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone K_g z γ' a b)
            SelfSimilarDoubleCone :=
        fun γ' a b => contDiffOn_linearizedChristoffelWithin (n := 1)
          (fun μ ν => (hK_pert.cn μ ν).of_le (by norm_num)) γ' a b
      have hpd1 : ∀ γ' : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => christoffelWithin SelfSimilarDoubleCone g z γ' α β -
              linearizedChristoffelWithin SelfSimilarDoubleCone K_g z γ' α β) γ' y =
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => christoffelWithin SelfSimilarDoubleCone g z γ' α β) γ' y -
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone K_g z γ' α β) γ' y :=
        fun γ' => partialDerivWithin_cone_sub_fn (hchr_c1 γ' α β) (hlchr_c1 γ' α β) γ' y hy
      have hpd2 : ∀ γ' : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => christoffelWithin SelfSimilarDoubleCone g z γ' α γ' -
              linearizedChristoffelWithin SelfSimilarDoubleCone K_g z γ' α γ') β y =
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => christoffelWithin SelfSimilarDoubleCone g z γ' α γ') β y -
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone K_g z γ' α γ') β y :=
        fun γ' => partialDerivWithin_cone_sub_fn (hchr_c1 γ' α γ') (hlchr_c1 γ' α γ') β y hy
      simp only [hpd1, hpd2, Fin.sum_univ_four]
      ring
    have hsum_rec := (BoundedCkWithinRec.fin4_sum fun γ =>
      (((hdGamma_rec γ α β).pd γ).sub ((hdGamma_rec γ α γ).pd β)).add
        (BoundedCkWithinRec.fin4_sum fun ρ =>
          (((hGamma_rec γ γ ρ).of_succ.mul (hGamma_rec ρ α β).of_succ).sub
            ((hGamma_rec γ β ρ).of_succ.mul (hGamma_rec ρ α γ).of_succ)))).neg
    have hbound_eq : 4 * ((C_dGamma * B ^ 2 + C_dGamma * B ^ 2) +
        4 * ((2 : ℝ) ^ 5 * (C_Gamma * B) * (C_Gamma * B) +
          (2 : ℝ) ^ 5 * (C_Gamma * B) * (C_Gamma * B))) = C_ric * B ^ 2 := by
      dsimp [C_ric]; ring
    rw [hbound_eq] at hsum_rec
    exact (hsum_rec.congr fun y hy => (hEq_dric y hy).symm).mono
      (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right C_qvv C_ric) (le_max_right 1 _)) (sq_nonneg B))
  exact ⟨hQvvR_rec, hdricR_rec⟩

/-! ## Part 3: Non-Perturbative Outgoing Shift Vanishing and Incoming-Cone `1`-Jet Vanishing -/

theorem partialDerivWithin_cone_const_mul_fn (c : ℝ) {f : Spacetime4 → ℝ}
    (hf : ContDiffOn ℝ 1 f SelfSimilarDoubleCone) (α : Fin 4)
    (y : Spacetime4) (hy : y ∈ SelfSimilarDoubleCone) :
    partialDerivWithin SelfSimilarDoubleCone (fun z => c * f z) α y =
      c * partialDerivWithin SelfSimilarDoubleCone f α y := by
  rw [partialDerivWithin_cone_mul_fn contDiffOn_const hf α y hy,
    partialDerivWithin_const, zero_mul, zero_add]

theorem partialDerivWithin_cone_fin3_sum_fn {F : Fin 3 → Spacetime4 → ℝ}
    (hF : ∀ i : Fin 3, ContDiffOn ℝ 1 (F i) SelfSimilarDoubleCone) (α : Fin 4)
    (y : Spacetime4) (hy : y ∈ SelfSimilarDoubleCone) :
    partialDerivWithin SelfSimilarDoubleCone (fun z => ∑ i : Fin 3, F i z) α y =
      ∑ i : Fin 3, partialDerivWithin SelfSimilarDoubleCone (F i) α y := by
  have heq : (fun z => ∑ i : Fin 3, F i z) = fun z => (F 0 z + F 1 z) + F 2 z := by
    funext z; rw [Fin.sum_univ_three]
  rw [heq, Fin.sum_univ_three,
    partialDerivWithin_cone_add_fn ((hF 0).add (hF 1)) (hF 2) α y hy,
    partialDerivWithin_cone_add_fn (hF 0) (hF 1) α y hy]

theorem partialDerivWithin_cone_fin4_sum_fn {F : Fin 4 → Spacetime4 → ℝ}
    (hF : ∀ i : Fin 4, ContDiffOn ℝ 1 (F i) SelfSimilarDoubleCone) (α : Fin 4)
    (y : Spacetime4) (hy : y ∈ SelfSimilarDoubleCone) :
    partialDerivWithin SelfSimilarDoubleCone (fun z => ∑ i : Fin 4, F i z) α y =
      ∑ i : Fin 4, partialDerivWithin SelfSimilarDoubleCone (F i) α y := by
  have heq : (fun z => ∑ i : Fin 4, F i z) = fun z => ((F 0 z + F 1 z) + F 2 z) + F 3 z := by
    funext z; rw [Fin.sum_univ_four]
  rw [heq, Fin.sum_univ_four,
    partialDerivWithin_cone_add_fn (((hF 0).add (hF 1)).add (hF 2)) (hF 3) α y hy,
    partialDerivWithin_cone_add_fn ((hF 0).add (hF 1)) (hF 2) α y hy,
    partialDerivWithin_cone_add_fn (hF 0) (hF 1) α y hy]

/-- Schwarz symmetry of domain-intrinsic mixed partial derivatives on `SelfSimilarDoubleCone`. -/
theorem partialDerivWithin_cone_comm {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 2 F SelfSimilarDoubleCone) (α β : Fin 4) :
    ∀ x ∈ SelfSimilarDoubleCone,
      partialDerivWithin SelfSimilarDoubleCone
        (partialDerivWithin SelfSimilarDoubleCone F α) β x =
      partialDerivWithin SelfSimilarDoubleCone
        (partialDerivWithin SelfSimilarDoubleCone F β) α x := by
  refine eqOn_selfSimilarDoubleCone_of_interior
    (contDiffOn_partialDerivWithin_succ (n := 0)
      (contDiffOn_partialDerivWithin_succ (n := 1) hF α) β).continuousOn
    (contDiffOn_partialDerivWithin_succ (n := 0)
      (contDiffOn_partialDerivWithin_succ (n := 1) hF β) α).continuousOn
    ?_
  intro x hx
  rw [partialDerivWithin_second_eq_on_interior F α β hx,
    partialDerivWithin_second_eq_on_interior F β α hx]
  exact partialDeriv_comm_of_contDiffAt
    (hF.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)) α β

/-- Non-perturbative outgoing shift and `q_{vv}` vanishing of `R = g - (η + ε • fgVDNLinearWave)`
along `OutgoingNullCone` whenever `HasOutgoingFGGeometry g` holds. -/
theorem remainder_outgoing_shift_and_qvv_eq_zero {g : Spacetime4 → MetricTensor4} (ε : ℝ)
    (hg : IsVShiftDoubleNullVacuumMetric g) (hOut : HasOutgoingFGGeometry g) :
    (∀ x ∈ OutgoingNullCone, ∀ i : Fin 3,
      dnShift (fun y => g y - (minkowskiMetric + ε • fgVDNLinearWave y)) i x = 0) ∧
    (∀ x ∈ OutgoingNullCone,
      dnQvv (fun y => g y - (minkowskiMetric + ε • fgVDNLinearWave y)) x = 0) := by
  have hshift_g := (hasOutgoingFGGeometry_iff_shift_eq_zero hg).mp hOut
  refine ⟨?_, ?_⟩
  · intro x hx i
    have hg0 := hshift_g x hx i
    have hm0 := bilinearEval_minkowski_outgoing_of_isSphereTangentVec
      (isSphereTangentVec_sphereProjVec i hx.1)
    have hf0 := fgVDNLinearWave_outgoing_shift_eq_zero hx i
    unfold dnShift bilinearEval at hg0 hm0 hf0 ⊢
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four] at hg0 hm0 hf0 ⊢
    linear_combination -(hg0 - hm0 - ε * hf0)
  · intro x hx
    have hx_cone := outgoingNullCone_subset_selfSimilarDoubleCone hx
    have hq_g : bilinearEval (g x) (outgoingNullGen x) (outgoingNullGen x) = 0 :=
      (outgoingNullGen_quad_nonneg_and_eq_zero_iff hg hx_cone).2.mpr (hshift_g x hx)
    have hm0 := bilinearEval_minkowski_outgoingNullGen_self hx.1
    have hf0 := fgVDNLinearWave_quad_outgoingNullGen hx.1
    rw [← bilinearEval_eq_dotProduct_mulVec] at hf0
    unfold dnQvv
    unfold bilinearEval at hq_g hm0 hf0 ⊢
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four] at hq_g hm0 hf0 ⊢
    linear_combination hq_g - hm0 - ε * hf0

theorem remainder_outgoing_psi_eq_zero {g : Spacetime4 → MetricTensor4} (ε : ℝ)
    (hgC1 : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g) (hOut : HasOutgoingFGGeometry g) :
    (∀ x ∈ OutgoingNullCone,
      dnPsiCurl (fun y => g y - (minkowskiMetric + ε • fgVDNLinearWave y)) x = 0) ∧
    (∀ x ∈ OutgoingNullCone,
      dnPsiDiv (fun y => g y - (minkowskiMetric + ε • fgVDNLinearWave y)) x = 0) := by
  let R := fun y => g y - (minkowskiMetric + ε • fgVDNLinearWave y)
  have hR_pert := isVShiftDoubleNullLinearPerturbation_remainder le_rfl ε hgC1 hg
  have hS0 := (remainder_outgoing_shift_and_qvv_eq_zero ε hg hOut).1
  have hso3 : ∀ i k : Fin 3, ∀ x ∈ OutgoingNullCone, so3DerivWithin k (dnShift R i) x = 0 :=
    fun i k x hx => so3DerivWithin_eq_zero_on_outgoingNullCone k
      (contDiffOn_dnShift hR_pert.cn i) (fun y hy => hS0 y hy i) hx
  refine ⟨?_, ?_⟩
  · intro x hx
    unfold dnPsiCurl
    exact Finset.sum_eq_zero fun k _ => hso3 k k x hx
  · intro x hx
    unfold dnPsiDiv
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i (dnShift R i) hx.1]
    fin_cases i <;> simp [hso3 _ _ x hx]

theorem smul_mem_incomingNullCone {x : Spacetime4} (hx : x ∈ IncomingNullCone)
    {c : ℝ} (hc : 0 < c) :
    c • x ∈ IncomingNullCone := by
  refine ⟨?_, ?_⟩
  · show 0 < spatialRadiusSq (c • x)
    rw [spatialRadiusSq_smul]
    exact mul_pos (sq_pos_of_pos hc) hx.1
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx.2, spatialRadius_smul_pos hc x]
    ring

theorem inv_spatialRadius_smul_mem_incomingUnitSphere {y : Spacetime4}
    (hy : y ∈ IncomingNullCone) :
    (spatialRadius y)⁻¹ • y ∈ IncomingNullCone ∧
    (spatialRadius y)⁻¹ • y ∈ UnitRadiusDoubleConeSlice := by
  have hr_pos : 0 < spatialRadius y := Real.sqrt_pos.mpr hy.1
  exact ⟨smul_mem_incomingNullCone hy (inv_pos.mpr hr_pos),
    inv_spatialRadius_smul_mem_unitRadiusDoubleConeSlice
      (incomingNullCone_subset_selfSimilarDoubleCone hy)⟩

/-- **Tangential Gradient Lemma on `IncomingNullCone`**:
if `f` is `C¹` on `SelfSimilarDoubleCone` and vanishes identically on `IncomingNullCone`, then at
every `x ∈ IncomingNullCone`, all tangential derivatives (`L_-`, `Ω_k`, `P_i`) vanish,
`L_+^W f(x) = 2 * dtWithin f x`, and `∂^W_σ f(x) = 2 * dvCovec x σ * dtWithin f x`. -/
theorem partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
    {f : Spacetime4 → ℝ} (hf : ContDiffOn ℝ 1 f SelfSimilarDoubleCone)
    (hzero : ∀ y ∈ IncomingNullCone, f y = 0) {x : Spacetime4} (hx : x ∈ IncomingNullCone) :
    (∑ α : Fin 4, incomingNullGen x α *
      partialDerivWithin SelfSimilarDoubleCone f α x = 0) ∧
    (∀ i : Fin 3, sphereProjDerivWithin i f x = 0) ∧
    (∑ α : Fin 4, outgoingNullGen x α *
      partialDerivWithin SelfSimilarDoubleCone f α x = 2 * dtWithin f x) ∧
    (∀ σ : Fin 4, partialDerivWithin SelfSimilarDoubleCone f σ x =
      2 * dvCovec x σ * dtWithin f x) := by
  have hx_cone := incomingNullCone_subset_selfSimilarDoubleCone hx
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx.1
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  let Lfd : Spacetime4 →L[ℝ] ℝ := fderivWithin ℝ f SelfSimilarDoubleCone x
  have hLfd_vec : ∀ V : Spacetime4,
      Lfd V = ∑ α : Fin 4, V α * partialDerivWithin SelfSimilarDoubleCone f α x := by
    intro V
    have hV : V = ∑ α : Fin 4, V α • Pi.single α (1 : ℝ) := by
      ext β; simp [Pi.single_apply]
    conv_lhs => arg 2; rw [hV]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  have h_rad : ∑ α : Fin 4, incomingNullGen x α *
      partialDerivWithin SelfSimilarDoubleCone f α x = 0 := by
    let Lray : ℝ →L[ℝ] Spacetime4 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x
    have hmaps : Set.MapsTo Lray (Set.Ioi (0 : ℝ)) SelfSimilarDoubleCone :=
      fun τ hτ => incomingNullCone_subset_selfSimilarDoubleCone (smul_mem_incomingNullCone hx hτ)
    have hdf : DifferentiableWithinAt ℝ f SelfSimilarDoubleCone x :=
      (hf x hx_cone).differentiableWithinAt one_ne_zero
    have hL1 : Lray 1 = x := by ext β; simp [Lray]
    have hfd1 : HasFDerivWithinAt f Lfd SelfSimilarDoubleCone (Lray 1) := by
      rw [hL1]; exact hdf.hasFDerivWithinAt
    have hray : HasDerivWithinAt Lray x (Set.Ioi (0 : ℝ)) 1 := by
      simpa [Lray] using Lray.hasDerivAt.hasDerivWithinAt
    have hcomp := (hfd1.comp_hasDerivWithinAt 1 hray hmaps).hasDerivAt
      (Ioi_mem_nhds zero_lt_one)
    have h0_ev : (f ∘ Lray) =ᶠ[𝓝 (1 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with τ hτ
      exact hzero (Lray τ) (smul_mem_incomingNullCone hx hτ)
    have h0_deriv := (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h0_ev
    have hLx0 : Lfd x = 0 := by
      have hu := hcomp.unique h0_deriv
      simpa [Lray] using hu
    have hx_eq : x = (-spatialRadius x) • incomingNullGen x :=
      homotheticVec_eq_smul_incomingNullGen_on_incomingNullCone hx
    rw [hx_eq, map_smul, smul_eq_mul, hLfd_vec] at hLx0
    have hneg_ne : -spatialRadius x ≠ 0 := neg_ne_zero.mpr hr_ne
    exact (mul_eq_zero.mp hLx0).resolve_left hneg_ne
  have h_so3 : ∀ k : Fin 3, so3DerivWithin k f x = 0 :=
    fun k => so3DerivWithin_eq_zero_on_incomingNullCone k hf hzero hx
  have h_proj : ∀ i : Fin 3, sphereProjDerivWithin i f x = 0 := by
    intro i
    rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i f hx.1]
    fin_cases i <;> simp [h_so3]
  have h_out : ∑ α : Fin 4, outgoingNullGen x α *
      partialDerivWithin SelfSimilarDoubleCone f α x = 2 * dtWithin f x := by
    have hsum_gen : ∀ α : Fin 4,
        incomingNullGen x α + outgoingNullGen x α = if α = 0 then (2 : ℝ) else 0 := by
      intro α; fin_cases α <;> simp <;> ring
    have hadd : (∑ α : Fin 4, incomingNullGen x α *
          partialDerivWithin SelfSimilarDoubleCone f α x) +
        (∑ α : Fin 4, outgoingNullGen x α *
          partialDerivWithin SelfSimilarDoubleCone f α x) = 2 * dtWithin f x := by
      rw [← Finset.sum_add_distrib]
      calc (∑ α : Fin 4, (incomingNullGen x α * partialDerivWithin SelfSimilarDoubleCone f α x +
              outgoingNullGen x α * partialDerivWithin SelfSimilarDoubleCone f α x))
          = ∑ α : Fin 4, (incomingNullGen x α + outgoingNullGen x α) *
              partialDerivWithin SelfSimilarDoubleCone f α x :=
            Finset.sum_congr rfl fun α _ => by ring
        _ = 2 * dtWithin f x := by
            simp only [hsum_gen, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
            unfold dtWithin; ring
    linarith [h_rad, hadd]
  refine ⟨h_rad, h_proj, h_out, fun σ => ?_⟩
  have hdec := congrArg Lfd (spacetime4_eq_null_sphereProj_decomp hx.1 (Pi.single σ (1 : ℝ)))
  have hL_single : Lfd (Pi.single σ (1 : ℝ)) =
      partialDerivWithin SelfSimilarDoubleCone f σ x := rfl
  have hdu_s : dotProduct (duCovec x) (Pi.single σ (1 : ℝ)) = duCovec x σ := by
    simp [dotProduct, Pi.single_apply]
  have hdv_s : dotProduct (dvCovec x) (Pi.single σ (1 : ℝ)) = dvCovec x σ := by
    simp [dotProduct, Pi.single_apply]
  have hL_in : Lfd (incomingNullGen x) = 0 := by rw [hLfd_vec]; exact h_rad
  have hL_out : Lfd (outgoingNullGen x) = 2 * dtWithin f x := by rw [hLfd_vec]; exact h_out
  have hL_pr : ∀ i : Fin 3, Lfd (sphereProjVec i x) = 0 := by
    intro i; rw [hLfd_vec]; exact h_proj i
  rw [hL_single, map_add, map_add, map_smul, map_smul, map_sum] at hdec
  simp only [smul_eq_mul, hdu_s, hdv_s, hL_in, hL_out, map_smul, hL_pr,
    mul_zero, zero_add, Finset.sum_const_zero, add_zero] at hdec
  linarith

theorem so3DerivWithin_eq_zero_on_incomingUnitSphere (k : Fin 3) {U : Spacetime4 → ℝ}
    (hU : ContDiffOn ℝ 1 U SelfSimilarDoubleCone)
    (hzero : ∀ y, y ∈ IncomingNullCone → y ∈ UnitRadiusDoubleConeSlice → U y = 0)
    {x : Spacetime4} (hx_in : x ∈ IncomingNullCone) (hx_sl : x ∈ UnitRadiusDoubleConeSlice) :
    so3DerivWithin k U x = 0 := by
  have hx_cone := incomingNullCone_subset_selfSimilarDoubleCone hx_in
  have hd : DifferentiableWithinAt ℝ U SelfSimilarDoubleCone x :=
    (hU x hx_cone).differentiableWithinAt one_ne_zero
  have hfd := hd.hasFDerivWithinAt
  have hmem_rot : ∀ θ : ℝ,
      so3RotCurve k x θ ∈ IncomingNullCone ∧ so3RotCurve k x θ ∈ UnitRadiusDoubleConeSlice := by
    intro θ
    have hr2 := spatialRadiusSq_so3RotCurve k x θ
    have ht0 : so3RotCurve k x θ 0 = x 0 := by fin_cases k <;> rfl
    refine ⟨⟨by rw [hr2]; exact hx_in.1, by rw [ht0, hx_in.2, spatialRadius, spatialRadius, hr2]⟩,
      ⟨by rw [hr2]; exact hx_sl.1, by rw [ht0]; exact hx_sl.2⟩⟩
  have hrot_cone : Set.MapsTo (so3RotCurve k x) Set.univ SelfSimilarDoubleCone :=
    fun θ _ => incomingNullCone_subset_selfSimilarDoubleCone (hmem_rot θ).1
  have hγ0 : so3RotCurve k x 0 = x := so3RotCurve_zero k x
  rw [← hγ0] at hfd
  have hcomp := (hfd.comp_hasDerivWithinAt 0
    (hasDerivAt_so3RotCurve_zero k x).hasDerivWithinAt hrot_cone).hasDerivAt Filter.univ_mem
  have hconst_zero : (U ∘ so3RotCurve k x) = fun _ => (0 : ℝ) := by
    funext θ; exact hzero _ (hmem_rot θ).1 (hmem_rot θ).2
  have h0_deriv : HasDerivAt (U ∘ so3RotCurve k x) 0 0 := by
    rw [hconst_zero]; exact hasDerivAt_const 0 0
  have heq := hcomp.unique h0_deriv
  rw [hγ0] at heq
  have hexp : (fderivWithin ℝ U SelfSimilarDoubleCone x) (so3Gen k x) = so3DerivWithin k U x := by
    have hv : so3Gen k x = ∑ α : Fin 4, so3Gen k x α • Pi.single α (1 : ℝ) := by
      ext β; simp [Pi.single_apply]
    conv_lhs => arg 2; rw [hv]
    rw [map_sum]
    unfold so3DerivWithin
    refine Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul]; rfl
  rw [← hexp]
  exact heq

theorem sphereProjDerivWithin_eq_zero_on_incomingUnitSphere (i : Fin 3) {U : Spacetime4 → ℝ}
    (hU : ContDiffOn ℝ 1 U SelfSimilarDoubleCone)
    (hzero : ∀ y, y ∈ IncomingNullCone → y ∈ UnitRadiusDoubleConeSlice → U y = 0)
    {x : Spacetime4} (hx_in : x ∈ IncomingNullCone) (hx_sl : x ∈ UnitRadiusDoubleConeSlice) :
    sphereProjDerivWithin i U x = 0 := by
  rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i U hx_in.1]
  fin_cases i <;>
    simp [so3DerivWithin_eq_zero_on_incomingUnitSphere _ hU hzero hx_in hx_sl]

/-- `(-1)`-homogeneity of partial derivatives of any `C¹` `0`-homogeneous function `F` on
`SelfSimilarDoubleCone`: `∂^W_σ F(x) = c * ∂^W_σ F(c • x)` for all `c > 0`. -/
theorem partialDerivWithin_smul_of_isZeroHomogOnCone {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone) (hHom : IsZeroHomogOnCone F)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) {c : ℝ} (hc : 0 < c) (σ : Fin 4) :
    partialDerivWithin SelfSimilarDoubleCone F σ x =
      c * partialDerivWithin SelfSimilarDoubleCone F σ (c • x) := by
  let Lc : Spacetime4 →L[ℝ] Spacetime4 := c • ContinuousLinearMap.id ℝ Spacetime4
  have hmaps : Set.MapsTo Lc SelfSimilarDoubleCone SelfSimilarDoubleCone :=
    fun y hy => smul_mem_selfSimilarDoubleCone hy hc
  have hcx : Lc x ∈ SelfSimilarDoubleCone := hmaps hx
  have hd_cx : DifferentiableWithinAt ℝ F SelfSimilarDoubleCone (Lc x) :=
    (hF (Lc x) hcx).differentiableWithinAt one_ne_zero
  have hcomp : HasFDerivWithinAt (F ∘ Lc)
      ((fderivWithin ℝ F SelfSimilarDoubleCone (Lc x)).comp Lc) SelfSimilarDoubleCone x :=
    hd_cx.hasFDerivWithinAt.comp x Lc.hasFDerivAt.hasFDerivWithinAt hmaps
  have hEqOn : Set.EqOn F (F ∘ Lc) SelfSimilarDoubleCone :=
    fun y hy => (eq_of_isZeroHomogOnCone_smul hF hHom hy hc).symm
  have hfd_eq := (hcomp.congr hEqOn (hEqOn hx)).fderivWithin
    (uniqueDiffOn_selfSimilarDoubleCone x hx)
  have happ := congrArg (fun T : Spacetime4 →L[ℝ] ℝ => T (Pi.single σ (1 : ℝ))) hfd_eq
  dsimp only [partialDerivWithin]
  rw [happ]
  simp [Lc, smul_eq_mul]

/-- Exact intrinsic partial derivatives of `incomingNullGen` across `SelfSimilarDoubleCone`. -/
theorem partialDerivWithin_incomingNullGen_eq (a γ : Fin 4) :
    ∀ y ∈ SelfSimilarDoubleCone,
      partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) γ y =
        fin4Select 0
          (-sphereProjVec 0 y a / spatialRadius y)
          (-sphereProjVec 1 y a / spatialRadius y)
          (-sphereProjVec 2 y a / spatialRadius y) γ := by
  have hcont_rhs : ContinuousOn
      (fun y : Spacetime4 =>
        fin4Select 0
          (-sphereProjVec 0 y a / spatialRadius y)
          (-sphereProjVec 1 y a / spatialRadius y)
          (-sphereProjVec 2 y a / spatialRadius y) γ) SelfSimilarDoubleCone := by
    fin_cases γ
    · simp only [fin4_mk_zero, fin4Select_zero]; exact continuousOn_const
    · simp only [fin4_mk_one, fin4Select_one]
      exact (contDiffOn_sphereProjVec 0 0 a).continuousOn.neg.div
        (contDiffOn_spatialRadius 0).continuousOn fun y hy => ne_of_gt (Real.sqrt_pos.mpr hy.1)
    · simp only [fin4_mk_two, fin4Select_two]
      exact (contDiffOn_sphereProjVec 0 1 a).continuousOn.neg.div
        (contDiffOn_spatialRadius 0).continuousOn fun y hy => ne_of_gt (Real.sqrt_pos.mpr hy.1)
    · simp only [fin4_mk_three, fin4Select_three]
      exact (contDiffOn_sphereProjVec 0 2 a).continuousOn.neg.div
        (contDiffOn_spatialRadius 0).continuousOn fun y hy => ne_of_gt (Real.sqrt_pos.mpr hy.1)
  refine eqOn_selfSimilarDoubleCone_of_interior
    (contDiffOn_partialDerivWithin_succ (n := 0) (contDiffOn_incomingNullGen 1 a) γ).continuousOn
    hcont_rhs ?_
  intro y hy
  rw [partialDerivWithin_eq_partialDeriv_on_interior _ γ hy]
  have hr_pos : 0 < spatialRadius y := Real.sqrt_pos.mpr hy.1
  have hr_ne : spatialRadius y ≠ 0 := ne_of_gt hr_pos
  have hr2_ne : spatialRadiusSq y ≠ 0 := ne_of_gt hy.1
  have hr_sq : spatialRadius y ^ 2 = spatialRadiusSq y := Real.sq_sqrt (le_of_lt hy.1)
  have hdr : DifferentiableAt ℝ spatialRadius y :=
    (contDiffAt_spatialRadius 1 hy.1).differentiableAt one_ne_zero
  fin_cases a <;> fin_cases γ
  all_goals
    simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      incomingNullGen_zero, incomingNullGen_one, incomingNullGen_two, incomingNullGen_three,
      sphereProjVec_zero, neg_zero, zero_div, partialDeriv_const]
  all_goals
    try (rw [partialDeriv_div_fn (differentiableAt_coord _ y).fun_neg hdr hr_ne,
           partialDeriv_neg, partialDeriv_coord, partialDeriv_spatialRadius_eq _ hy.1]
         simp only [sphereProjVec, fin3_succ_zero, fin3_succ_one, fin3_succ_two,
           Fin.isValue, Fin.reduceEq, ↓reduceIte]
         try (field_simp [hr_ne, hr2_ne]; rw [hr_sq]; ring))

theorem sum_partialDerivWithin_incomingNullGen_mul_dvCovec_eq_zero
    {y : Spacetime4} (hy : y ∈ SelfSimilarDoubleCone) (δ : Fin 4) :
    (∑ a : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) δ y *
        dvCovec y a) = 0 := by
  simp only [partialDerivWithin_incomingNullGen_eq _ δ y hy]
  fin_cases δ
  · simp
  · have h0 := dvCovec_dot_of_isSphereTangentVec (isSphereTangentVec_sphereProjVec 0 hy.1)
    simp only [fin4_mk_one, fin4Select_one, dotProduct, Fin.sum_univ_four,
      sphereProjVec_zero, neg_zero, zero_div, mul_zero, zero_mul, zero_add] at h0 ⊢
    calc (-sphereProjVec 0 y 1 / spatialRadius y) * dvCovec y 1 +
            (-sphereProjVec 0 y 2 / spatialRadius y) * dvCovec y 2 +
            (-sphereProjVec 0 y 3 / spatialRadius y) * dvCovec y 3
        = -(dvCovec y 1 * sphereProjVec 0 y 1 + dvCovec y 2 * sphereProjVec 0 y 2 +
              dvCovec y 3 * sphereProjVec 0 y 3) / spatialRadius y := by ring
      _ = 0 := by rw [h0, neg_zero, zero_div]
  · have h1 := dvCovec_dot_of_isSphereTangentVec (isSphereTangentVec_sphereProjVec 1 hy.1)
    simp only [fin4_mk_two, fin4Select_two, dotProduct, Fin.sum_univ_four,
      sphereProjVec_zero, neg_zero, zero_div, mul_zero, zero_mul, zero_add] at h1 ⊢
    calc (-sphereProjVec 1 y 1 / spatialRadius y) * dvCovec y 1 +
            (-sphereProjVec 1 y 2 / spatialRadius y) * dvCovec y 2 +
            (-sphereProjVec 1 y 3 / spatialRadius y) * dvCovec y 3
        = -(dvCovec y 1 * sphereProjVec 1 y 1 + dvCovec y 2 * sphereProjVec 1 y 2 +
              dvCovec y 3 * sphereProjVec 1 y 3) / spatialRadius y := by ring
      _ = 0 := by rw [h1, neg_zero, zero_div]
  · have h2 := dvCovec_dot_of_isSphereTangentVec (isSphereTangentVec_sphereProjVec 2 hy.1)
    simp only [fin4_mk_three, fin4Select_three, dotProduct, Fin.sum_univ_four,
      sphereProjVec_zero, neg_zero, zero_div, mul_zero, zero_mul, zero_add] at h2 ⊢
    calc (-sphereProjVec 2 y 1 / spatialRadius y) * dvCovec y 1 +
            (-sphereProjVec 2 y 2 / spatialRadius y) * dvCovec y 2 +
            (-sphereProjVec 2 y 3 / spatialRadius y) * dvCovec y 3
        = -(dvCovec y 1 * sphereProjVec 2 y 1 + dvCovec y 2 * sphereProjVec 2 y 2 +
              dvCovec y 3 * sphereProjVec 2 y 3) / spatialRadius y := by ring
      _ = 0 := by rw [h2, neg_zero, zero_div]

/-- Unconditional `C^n` regularity of `(g y)⁻¹` on `SelfSimilarDoubleCone` for any
`IsVShiftDoubleNullVacuumMetric g` (via `(g y).det < 0` from `IsLorentzianSignature4`). -/
theorem contDiffOn_metric_inv_of_vacuum {n : ℕ} {g : Spacetime4 → MetricTensor4}
    (hgCn : ∀ μ ν : Fin 4, ContDiffOn ℝ (n : WithTop ℕ∞) (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g) (γ δ : Fin 4) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (fun y => (g y)⁻¹ γ δ) SelfSimilarDoubleCone := by
  have hdet3 : ∀ (r_idx c_idx : Fin 3 → Fin 4),
      ContDiffOn ℝ (n : WithTop ℕ∞)
        (fun y => (Matrix.of fun p q : Fin 3 => g y (r_idx p) (c_idx q)).det)
        SelfSimilarDoubleCone := by
    intro r_idx c_idx
    have hrew : (fun y => (Matrix.of fun p q : Fin 3 => g y (r_idx p) (c_idx q)).det) =
        fun y =>
          (((g y (r_idx 0) (c_idx 0) * g y (r_idx 1) (c_idx 1)) * g y (r_idx 2) (c_idx 2) +
            (g y (r_idx 0) (c_idx 1) * g y (r_idx 1) (c_idx 2)) * g y (r_idx 2) (c_idx 0)) +
           (g y (r_idx 0) (c_idx 2) * g y (r_idx 1) (c_idx 0)) * g y (r_idx 2) (c_idx 1)) -
          (((g y (r_idx 0) (c_idx 2) * g y (r_idx 1) (c_idx 1)) * g y (r_idx 2) (c_idx 0) +
            (g y (r_idx 0) (c_idx 0) * g y (r_idx 1) (c_idx 2)) * g y (r_idx 2) (c_idx 1)) +
           (g y (r_idx 0) (c_idx 1) * g y (r_idx 1) (c_idx 0)) * g y (r_idx 2) (c_idx 2)) := by
      funext y; rw [Matrix.det_fin_three]; simp only [Matrix.of_apply]; ring
    rw [hrew]
    have m3 : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : Fin 3),
        ContDiffOn ℝ (n : WithTop ℕ∞)
          (fun y => (g y (r_idx a₁) (c_idx b₁) * g y (r_idx a₂) (c_idx b₂)) *
            g y (r_idx a₃) (c_idx b₃)) SelfSimilarDoubleCone :=
      fun a₁ b₁ a₂ b₂ a₃ b₃ => ((hgCn _ _).mul (hgCn _ _)).mul (hgCn _ _)
    exact (((m3 0 0 1 1 2 2).add (m3 0 1 1 2 2 0)).add (m3 0 2 1 0 2 1)).sub
      (((m3 0 2 1 1 2 0).add (m3 0 0 1 2 2 1)).add (m3 0 1 1 0 2 2))
  have hdet4 : ContDiffOn ℝ (n : WithTop ℕ∞) (fun y => (g y).det) SelfSimilarDoubleCone := by
    have hrew : (fun y => (g y).det) =
        fun y => ∑ j : Fin 4,
          (-1 : ℝ) ^ (j : ℕ) *
            (g y 0 j * (Matrix.of fun p q : Fin 3 => g y p.succ (j.succAbove q)).det) := by
      funext y; rw [Matrix.det_succ_row_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [Matrix.submatrix]; ring
    rw [hrew]
    exact ContDiffOn.sum fun j _ =>
      contDiffOn_const.mul ((hgCn 0 j).mul (hdet3 Fin.succ j.succAbove))
  have hadj : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun y => (g y).adjugate γ δ) SelfSimilarDoubleCone := by
    have hrew : (fun y => (g y).adjugate γ δ) =
        fun y => (-1 : ℝ) ^ ((δ : ℕ) + (γ : ℕ)) *
          (Matrix.of fun p q : Fin 3 => g y (δ.succAbove p) (γ.succAbove q)).det := by
      funext y; rw [Matrix.adjugate_fin_succ_eq_det_submatrix]; rfl
    rw [hrew]
    exact contDiffOn_const.mul (hdet3 δ.succAbove γ.succAbove)
  have hdet_ne : ∀ y ∈ SelfSimilarDoubleCone, (g y).det ≠ 0 :=
    fun y hy => ne_of_lt (hg.1 y hy).1.2.1
  have hrew_inv : (fun y => (g y)⁻¹ γ δ) = fun y => ((g y).det)⁻¹ * (g y).adjugate γ δ := by
    funext y; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hrew_inv]
  exact (hdet4.inv hdet_ne).mul hadj

/-- Unconditional matrix-inverse derivative formula
`∂^W_σ ((g ·)⁻¹ γ δ)(x) = -∑ μ, ∑ ν, (g x)⁻¹ γ μ * ∂^W_σ (g · μ ν - η μ ν)(x) * (g x)⁻¹ ν δ`
everywhere on `SelfSimilarDoubleCone` for any `C¹` `IsVShiftDoubleNullVacuumMetric g`. -/
theorem partialDerivWithin_metric_inv_of_vacuum {g : Spacetime4 → MetricTensor4}
    (hgC1 : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) (γ δ σ : Fin 4) :
    partialDerivWithin SelfSimilarDoubleCone (fun y => (g y)⁻¹ γ δ) σ x =
      -∑ μ : Fin 4, ∑ ν : Fin 4,
        (g x)⁻¹ γ μ *
          partialDerivWithin SelfSimilarDoubleCone (fun y => g y μ ν - minkowskiMetric μ ν) σ x *
          (g x)⁻¹ ν δ := by
  have hinv_c1 : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun y => (g y)⁻¹ a b) SelfSimilarDoubleCone :=
    fun a b => contDiffOn_metric_inv_of_vacuum hgC1 hg a b
  have hUnit : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.1 x hx).1.2.1)
  have hleft : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul (g x) hUnit
  have hrow : ∀ μ : Fin 4,
      (∑ ν : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone (fun y => g y μ ν - minkowskiMetric μ ν) σ x *
          (g x)⁻¹ ν δ) +
      (∑ ν : Fin 4,
        g x μ ν * partialDerivWithin SelfSimilarDoubleCone (fun y => (g y)⁻¹ ν δ) σ x) = 0 := by
    intro μ
    have hprod_eq : ∀ y ∈ SelfSimilarDoubleCone,
        (∑ ν : Fin 4, g y μ ν * (g y)⁻¹ ν δ) = (1 : MetricTensor4) μ δ := by
      intro y hy
      have hU : IsUnit (g y).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.1 y hy).1.2.1)
      exact congrFun (congrFun (Matrix.mul_nonsing_inv (g y) hU) μ) δ
    have hpd0 : partialDerivWithin SelfSimilarDoubleCone
        (fun y => ∑ ν : Fin 4, g y μ ν * (g y)⁻¹ ν δ) σ x = 0 := by
      rw [partialDerivWithin_cone_congr hprod_eq hx σ, partialDerivWithin_const]
    rw [partialDerivWithin_cone_fin4_sum_fn
      (fun ν => (hgC1 μ ν).mul (hinv_c1 ν δ)) σ x hx] at hpd0
    have hterm : ∀ ν : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone (fun y => g y μ ν * (g y)⁻¹ ν δ) σ x =
          partialDerivWithin SelfSimilarDoubleCone (fun y => g y μ ν - minkowskiMetric μ ν) σ x *
            (g x)⁻¹ ν δ +
          g x μ ν * partialDerivWithin SelfSimilarDoubleCone (fun y => (g y)⁻¹ ν δ) σ x := by
      intro ν
      rw [partialDerivWithin_cone_mul_fn (hgC1 μ ν) (hinv_c1 ν δ) σ x hx,
        partialDerivWithin_cone_sub_fn (hgC1 μ ν) contDiffOn_const σ x hx,
        partialDerivWithin_const, sub_zero]
    simp only [hterm, Finset.sum_add_distrib] at hpd0
    exact hpd0
  have hsum0 : ∑ μ : Fin 4, (g x)⁻¹ γ μ *
      ((∑ ν : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone (fun y => g y μ ν - minkowskiMetric μ ν) σ x *
            (g x)⁻¹ ν δ) +
        (∑ ν : Fin 4,
          g x μ ν * partialDerivWithin SelfSimilarDoubleCone (fun y => (g y)⁻¹ ν δ) σ x)) = 0 :=
    Finset.sum_eq_zero fun μ _ => by rw [hrow μ, mul_zero]
  have hid_inv : ∑ μ : Fin 4, (g x)⁻¹ γ μ *
      (∑ ν : Fin 4, g x μ ν *
        partialDerivWithin SelfSimilarDoubleCone (fun y => (g y)⁻¹ ν δ) σ x) =
      partialDerivWithin SelfSimilarDoubleCone (fun y => (g y)⁻¹ γ δ) σ x := by
    calc (∑ μ : Fin 4, (g x)⁻¹ γ μ *
          (∑ ν : Fin 4, g x μ ν *
            partialDerivWithin SelfSimilarDoubleCone (fun y => (g y)⁻¹ ν δ) σ x))
        = ∑ ν : Fin 4, ((g x)⁻¹ * g x) γ ν *
            partialDerivWithin SelfSimilarDoubleCone (fun y => (g y)⁻¹ ν δ) σ x := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = partialDerivWithin SelfSimilarDoubleCone (fun y => (g y)⁻¹ γ δ) σ x := by
            rw [hleft]
            simp [Matrix.one_apply]
  have hexp : ∑ μ : Fin 4, (g x)⁻¹ γ μ *
      (∑ ν : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone (fun y => g y μ ν - minkowskiMetric μ ν) σ x *
          (g x)⁻¹ ν δ) =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (g x)⁻¹ γ μ *
          partialDerivWithin SelfSimilarDoubleCone (fun y => g y μ ν - minkowskiMetric μ ν) σ x *
          (g x)⁻¹ ν δ := by
    simp only [Fin.sum_univ_four]; ring
  have hsplit : (∑ μ : Fin 4, (g x)⁻¹ γ μ *
      ((∑ ν : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone (fun y => g y μ ν - minkowskiMetric μ ν) σ x *
            (g x)⁻¹ ν δ) +
        (∑ ν : Fin 4,
          g x μ ν * partialDerivWithin SelfSimilarDoubleCone (fun y => (g y)⁻¹ ν δ) σ x))) =
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (g x)⁻¹ γ μ *
          partialDerivWithin SelfSimilarDoubleCone (fun y => g y μ ν - minkowskiMetric μ ν) σ x *
          (g x)⁻¹ ν δ) +
      partialDerivWithin SelfSimilarDoubleCone (fun y => (g y)⁻¹ γ δ) σ x := by
    rw [← hexp, ← hid_inv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => by ring
  linarith [hsum0, hsplit]

theorem metric_inv_isSymm_of_vacuum {g : Spacetime4 → MetricTensor4}
    (hg : IsVShiftDoubleNullVacuumMetric g) {y : Spacetime4} (hy : y ∈ SelfSimilarDoubleCone) :
    (g y)⁻¹.IsSymm := by
  have hSymm : (g y).IsSymm := (hg.1 y hy).1.1
  have hUnit : IsUnit (g y).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.1 y hy).1.2.1)
  have hright : g y * (g y)⁻¹ = 1 := Matrix.mul_nonsing_inv (g y) hUnit
  ext γ δ
  have hmul : (Matrix.transpose ((g y)⁻¹) * g y * (g y)⁻¹) = (g y)⁻¹ := by
    have h1 := congrArg Matrix.transpose hright
    rw [Matrix.transpose_mul, hSymm.eq, Matrix.transpose_one] at h1
    rw [h1, Matrix.one_mul]
  rw [Matrix.mul_assoc, hright, Matrix.mul_one] at hmul
  exact congrFun (congrFun hmul γ) δ

/-- Exact non-perturbative decomposition of `Ric^W(g) - DRic^W(g - η)` across
`SelfSimilarDoubleCone` for any `C²` `IsVShiftDoubleNullVacuumMetric g`. -/
theorem ricci_sub_linearizedRicci_decomp {g : Spacetime4 → MetricTensor4}
    (hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) (a b : Fin 4) :
    let K_g := fun y => g y - minkowskiMetric
    let dA := fun y γ δ => (g y)⁻¹ γ δ - minkowskiMetric γ δ
    let pre := fun y δ μ ν => preChristoffelWithin SelfSimilarDoubleCone K_g y δ μ ν
    ricciTensorWithin SelfSimilarDoubleCone g x a b -
      linearizedRicciWithin SelfSimilarDoubleCone K_g x a b =
    (∑ γ : Fin 4, ∑ δ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x * pre x δ a b) -
    (∑ γ : Fin 4, ∑ δ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) b x * pre x δ a γ) +
    (∑ γ : Fin 4, ∑ δ : Fin 4,
      dA x γ δ *
        (partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
          partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x)) +
    (∑ γ : Fin 4, ∑ ρ : Fin 4,
      christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
        christoffelWithin SelfSimilarDoubleCone g x ρ a b) -
    (∑ γ : Fin 4, ∑ ρ : Fin 4,
      christoffelWithin SelfSimilarDoubleCone g x γ b ρ *
        christoffelWithin SelfSimilarDoubleCone g x ρ a γ) := by
  intro K_g dA pre
  have hK_pert := isVShiftDoubleNullLinearPerturbation_sub_minkowski (by norm_num : 1 ≤ 2) hgC2 hg
  have hdA_c1 : ∀ γ δ : Fin 4, ContDiffOn ℝ 1 (fun y => dA y γ δ) SelfSimilarDoubleCone :=
    fun γ δ => ((contDiffOn_metric_inv_of_vacuum hgC2 hg γ δ).sub contDiffOn_const).of_le
      (by norm_num)
  have hpre_c1 : ∀ δ μ ν : Fin 4, ContDiffOn ℝ 1 (fun y => pre y δ μ ν) SelfSimilarDoubleCone := by
    intro δ μ ν
    unfold pre preChristoffelWithin
    refine contDiffOn_const.mul ?_
    exact ((contDiffOn_partialDerivWithin_succ (hK_pert.cn δ ν) μ).add
      (contDiffOn_partialDerivWithin_succ (hK_pert.cn δ μ) ν)).sub
      (contDiffOn_partialDerivWithin_succ (hK_pert.cn μ ν) δ)
  have hg_pd_eq : ∀ μ ν σ : Fin 4, ∀ y ∈ SelfSimilarDoubleCone,
      partialDerivWithin SelfSimilarDoubleCone (fun z => g z μ ν) σ y =
        partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) σ y := by
    intro μ ν σ y hy
    have hrew : (fun z => g z μ ν) = fun z => minkowskiMetric μ ν + K_g z μ ν := by
      funext z; dsimp only [K_g]; simp
    rw [hrew, partialDerivWithin_cone_add_fn contDiffOn_const
      ((hK_pert.cn μ ν).of_le (by norm_num)) σ y hy,
      partialDerivWithin_const, zero_add]
  have hdchr_eq : ∀ γ μ ν : Fin 4, ∀ y ∈ SelfSimilarDoubleCone,
      christoffelWithin SelfSimilarDoubleCone g y γ μ ν -
        linearizedChristoffelWithin SelfSimilarDoubleCone K_g y γ μ ν =
        ∑ δ : Fin 4, dA y γ δ * pre y δ μ ν := by
    intro γ μ ν y hy
    unfold christoffelWithin linearizedChristoffelWithin
    dsimp only [dA, pre]
    unfold preChristoffelWithin
    simp only [hg_pd_eq _ _ _ y hy, Fin.sum_univ_four]
    ring
  have hchr_c1 : ∀ γ μ ν : Fin 4,
      ContDiffOn ℝ 1 (fun y => christoffelWithin SelfSimilarDoubleCone g y γ μ ν)
        SelfSimilarDoubleCone := by
    intro γ μ ν
    have hcongr : ∀ y ∈ SelfSimilarDoubleCone,
        (∑ δ : Fin 4, (g y)⁻¹ γ δ * pre y δ μ ν) =
          christoffelWithin SelfSimilarDoubleCone g y γ μ ν := by
      intro y hy
      unfold christoffelWithin
      dsimp only [pre]
      unfold preChristoffelWithin
      simp only [hg_pd_eq _ _ _ y hy, Fin.sum_univ_four]
      ring
    exact (ContDiffOn.sum fun δ _ =>
      ((contDiffOn_metric_inv_of_vacuum hgC2 hg γ δ).of_le (by norm_num)).mul
        (hpre_c1 δ μ ν)).congr fun y hy => (hcongr y hy).symm
  have hlchr_c1 : ∀ γ μ ν : Fin 4,
      ContDiffOn ℝ 1 (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone K_g y γ μ ν)
        SelfSimilarDoubleCone :=
    fun γ μ ν => contDiffOn_linearizedChristoffelWithin (n := 1) hK_pert.cn γ μ ν
  simp only [ricciTensorWithin, riemannTensorWithin, linearizedRicciWithin, Matrix.of_apply]
  have hpd1 : ∀ γ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone
        (fun y => christoffelWithin SelfSimilarDoubleCone g y γ a b) γ x -
      partialDerivWithin SelfSimilarDoubleCone
        (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone K_g y γ a b) γ x =
      ∑ δ : Fin 4,
        (partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x * pre x δ a b +
          dA x γ δ * partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x) := by
    intro γ
    rw [← partialDerivWithin_cone_sub_fn (hchr_c1 γ a b) (hlchr_c1 γ a b) γ x hx,
      partialDerivWithin_cone_congr (hdchr_eq γ a b) hx γ,
      partialDerivWithin_cone_fin4_sum_fn (fun δ => (hdA_c1 γ δ).mul (hpre_c1 δ a b)) γ x hx]
    refine Finset.sum_congr rfl fun δ _ =>
      partialDerivWithin_cone_mul_fn (hdA_c1 γ δ) (hpre_c1 δ a b) γ x hx
  have hpd2 : ∀ γ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone
        (fun y => christoffelWithin SelfSimilarDoubleCone g y γ a γ) b x -
      partialDerivWithin SelfSimilarDoubleCone
        (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone K_g y γ a γ) b x =
      ∑ δ : Fin 4,
        (partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) b x * pre x δ a γ +
          dA x γ δ * partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x) := by
    intro γ
    rw [← partialDerivWithin_cone_sub_fn (hchr_c1 γ a γ) (hlchr_c1 γ a γ) b x hx,
      partialDerivWithin_cone_congr (hdchr_eq γ a γ) hx b,
      partialDerivWithin_cone_fin4_sum_fn (fun δ => (hdA_c1 γ δ).mul (hpre_c1 δ a γ)) b x hx]
    refine Finset.sum_congr rfl fun δ _ =>
      partialDerivWithin_cone_mul_fn (hdA_c1 γ δ) (hpre_c1 δ a γ) b x hx
  calc (∑ γ : Fin 4,
          (partialDerivWithin SelfSimilarDoubleCone
              (fun y => christoffelWithin SelfSimilarDoubleCone g y γ a b) γ x -
            partialDerivWithin SelfSimilarDoubleCone
              (fun y => christoffelWithin SelfSimilarDoubleCone g y γ a γ) b x +
            ∑ ρ : Fin 4,
              (christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
                  christoffelWithin SelfSimilarDoubleCone g x ρ a b -
                christoffelWithin SelfSimilarDoubleCone g x γ b ρ *
                  christoffelWithin SelfSimilarDoubleCone g x ρ a γ))) -
        (∑ γ : Fin 4,
          (partialDerivWithin SelfSimilarDoubleCone
              (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone K_g y γ a b) γ x -
            partialDerivWithin SelfSimilarDoubleCone
              (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone K_g y γ a γ) b x))
      = ∑ γ : Fin 4,
          ((partialDerivWithin SelfSimilarDoubleCone
              (fun y => christoffelWithin SelfSimilarDoubleCone g y γ a b) γ x -
            partialDerivWithin SelfSimilarDoubleCone
              (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone K_g y γ a b) γ x) -
           (partialDerivWithin SelfSimilarDoubleCone
              (fun y => christoffelWithin SelfSimilarDoubleCone g y γ a γ) b x -
            partialDerivWithin SelfSimilarDoubleCone
              (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone K_g y γ a γ) b x) +
           ∑ ρ : Fin 4,
              (christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
                  christoffelWithin SelfSimilarDoubleCone g x ρ a b -
                christoffelWithin SelfSimilarDoubleCone g x γ b ρ *
                  christoffelWithin SelfSimilarDoubleCone g x ρ a γ)) := by
        simp only [Fin.sum_univ_four]; ring
    _ = _ := by
        simp only [hpd1, hpd2, Fin.sum_univ_four]
        ring

theorem fin4_double_sum_symm_antisym {S A : Fin 4 → Fin 4 → ℝ}
    (hS : ∀ p q : Fin 4, S q p = S p q)
    (hA : ∀ p q : Fin 4, A q p = -A p q) :
    (∑ p : Fin 4, ∑ q : Fin 4, S p q * A p q) = 0 := by
  have hd : ∀ p : Fin 4, A p p = 0 := fun p => by linarith [hA p p]
  simp only [Fin.sum_univ_four]
  rw [hS 1 0, hS 2 0, hS 2 1, hS 3 0, hS 3 1, hS 3 2,
    hd 0, hd 1, hd 2, hd 3,
    hA 1 0, hA 2 0, hA 2 1, hA 3 0, hA 3 1, hA 3 2]
  ring

theorem fin4_quad_sum_dA (L P B : Fin 4 → ℝ) (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, L a * P b *
      (∑ γ : Fin 4, ∑ δ : Fin 4,
        (-(1 / 2 : ℝ) * (L γ * B δ + B γ * L δ)) * W δ a b γ)) =
    -(1 / 2 : ℝ) * (∑ b : Fin 4, ∑ δ : Fin 4, P b * B δ *
      (∑ a : Fin 4, ∑ γ : Fin 4, L a * L γ * W δ a b γ)) -
    (1 / 2 : ℝ) * (∑ b : Fin 4, ∑ γ : Fin 4, P b * B γ *
      (∑ a : Fin 4, ∑ δ : Fin 4, L a * L δ * W δ a b γ)) := by
  have h1 : ∀ a b : Fin 4,
      L a * P b * (∑ γ : Fin 4, ∑ δ : Fin 4,
        (-(1 / 2 : ℝ) * (L γ * B δ + B γ * L δ)) * W δ a b γ) =
      (-(1 / 2 : ℝ)) * (∑ γ : Fin 4, ∑ δ : Fin 4, P b * B δ * (L a * L γ * W δ a b γ)) +
      (-(1 / 2 : ℝ)) * (∑ γ : Fin 4, ∑ δ : Fin 4, P b * B γ * (L a * L δ * W δ a b γ)) := by
    intro a b
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, show ∀ γ δ : Fin 4,
      L a * P b * (-(1 / 2 : ℝ) * (L γ * B δ + B γ * L δ) * W δ a b γ) =
      (-(1 / 2 : ℝ)) * (P b * B δ * (L a * L γ * W δ a b γ)) +
      (-(1 / 2 : ℝ)) * (P b * B γ * (L a * L δ * W δ a b γ)) by intros; ring]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA : (∑ a : Fin 4, ∑ b : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
      P b * B δ * (L a * L γ * W δ a b γ)) =
      ∑ b : Fin 4, ∑ δ : Fin 4, P b * B δ *
        (∑ a : Fin 4, ∑ γ : Fin 4, L a * L γ * W δ a b γ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc (∑ a : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, P b * B δ * (L a * L γ * W δ a b γ))
        = ∑ a : Fin 4, ∑ δ : Fin 4, ∑ γ : Fin 4, P b * B δ * (L a * L γ * W δ a b γ) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ δ : Fin 4, ∑ a : Fin 4, ∑ γ : Fin 4, P b * B δ * (L a * L γ * W δ a b γ) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hB : (∑ a : Fin 4, ∑ b : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
      P b * B γ * (L a * L δ * W δ a b γ)) =
      ∑ b : Fin 4, ∑ γ : Fin 4, P b * B γ *
        (∑ a : Fin 4, ∑ δ : Fin 4, L a * L δ * W δ a b γ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  simp_rw [h1]
  simp only [Finset.sum_add_distrib]
  have hc1 : (∑ a : Fin 4, ∑ b : Fin 4,
      (-(1 / 2 : ℝ)) * ∑ γ : Fin 4, ∑ δ : Fin 4, P b * B δ * (L a * L γ * W δ a b γ)) =
      (-(1 / 2 : ℝ)) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        P b * B δ * (L a * L γ * W δ a b γ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hc2 : (∑ a : Fin 4, ∑ b : Fin 4,
      (-(1 / 2 : ℝ)) * ∑ γ : Fin 4, ∑ δ : Fin 4, P b * B γ * (L a * L δ * W δ a b γ)) =
      (-(1 / 2 : ℝ)) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        P b * B γ * (L a * L δ * W δ a b γ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  rw [hc1, hc2, hA, hB]
  ring

theorem fin4_quad_sum_T1 (L P : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → ℝ)
    (Q : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, L a * P b * (∑ γ : Fin 4, ∑ δ : Fin 4, D γ δ * Q δ a b)) =
    ∑ γ : Fin 4, ∑ δ : Fin 4, D γ δ * (∑ a : Fin 4, ∑ b : Fin 4, L a * P b * Q δ a b) := by
  have h1 : ∀ a b : Fin 4,
      L a * P b * (∑ γ : Fin 4, ∑ δ : Fin 4, D γ δ * Q δ a b) =
      ∑ γ : Fin 4, ∑ δ : Fin 4, D γ δ * (L a * P b * Q δ a b) := by
    intro a b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ => by ring
  simp_rw [h1]
  calc (∑ a : Fin 4, ∑ b : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, D γ δ * (L a * P b * Q δ a b))
      = ∑ a : Fin 4, ∑ γ : Fin 4, ∑ b : Fin 4, ∑ δ : Fin 4, D γ δ * (L a * P b * Q δ a b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ γ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ δ : Fin 4, D γ δ * (L a * P b * Q δ a b) :=
        Finset.sum_comm
    _ = ∑ γ : Fin 4, ∑ a : Fin 4, ∑ δ : Fin 4, ∑ b : Fin 4, D γ δ * (L a * P b * Q δ a b) :=
        Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, D γ δ * (L a * P b * Q δ a b) :=
        Finset.sum_congr rfl fun γ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

theorem fin4_quad_sum_T2 (L P : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Q : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, L a * P b * (∑ γ : Fin 4, ∑ δ : Fin 4, D b γ δ * Q δ a γ)) =
    ∑ b : Fin 4, P b *
      (∑ γ : Fin 4, ∑ δ : Fin 4, D b γ δ * (∑ a : Fin 4, L a * Q δ a γ)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : ∀ a : Fin 4,
      L a * P b * (∑ γ : Fin 4, ∑ δ : Fin 4, D b γ δ * Q δ a γ) =
      ∑ γ : Fin 4, ∑ δ : Fin 4, P b * (D b γ δ * (L a * Q δ a γ)) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.mul_sum]
  exact (Finset.mul_sum _ _ _).symm

theorem fin4_double_sum_lin5 (L P : Fin 4 → ℝ)
    (X1 X2 X3 X4 X5 : Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, L a * P b *
      (X1 a b - X2 a b + X3 a b + X4 a b - X5 a b)) =
    (∑ a : Fin 4, ∑ b : Fin 4, L a * P b * X1 a b) -
    (∑ a : Fin 4, ∑ b : Fin 4, L a * P b * X2 a b) +
    (∑ a : Fin 4, ∑ b : Fin 4, L a * P b * X3 a b) +
    (∑ a : Fin 4, ∑ b : Fin 4, L a * P b * X4 a b) -
    (∑ a : Fin 4, ∑ b : Fin 4, L a * P b * X5 a b) := by
  simp only [Fin.sum_univ_four]; ring

theorem fin4_triple_sum_T4b (A : Fin 4 → Fin 4 → ℝ)
    (hA_sym : ∀ γ δ : Fin 4, A γ δ = A δ γ)
    (Q : Fin 4 → Fin 4 → ℝ) (U V W Z : Fin 4 → ℝ) :
    (∑ γ : Fin 4, ∑ ρ : Fin 4,
      (∑ δ : Fin 4, A γ δ * Q δ ρ) *
      ((1 / 2 : ℝ) * U γ * V ρ + (1 / 4 : ℝ) * W ρ * Z γ)) =
    ∑ δ : Fin 4, ∑ ρ : Fin 4, Q δ ρ *
      ((1 / 2 : ℝ) * V ρ * (∑ γ : Fin 4, A δ γ * U γ) +
       (1 / 4 : ℝ) * W ρ * (∑ γ : Fin 4, A δ γ * Z γ)) := by
  have h1 : ∀ γ ρ : Fin 4,
      (∑ δ : Fin 4, A γ δ * Q δ ρ) *
        ((1 / 2 : ℝ) * U γ * V ρ + (1 / 4 : ℝ) * W ρ * Z γ) =
      ∑ δ : Fin 4,
        (Q δ ρ * ((1 / 2 : ℝ) * V ρ * (A δ γ * U γ)) +
         Q δ ρ * ((1 / 4 : ℝ) * W ρ * (A δ γ * Z γ))) := by
    intro γ ρ
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [hA_sym γ δ]
    ring
  simp_rw [h1]
  calc (∑ γ : Fin 4, ∑ ρ : Fin 4, ∑ δ : Fin 4,
          (Q δ ρ * ((1 / 2 : ℝ) * V ρ * (A δ γ * U γ)) +
           Q δ ρ * ((1 / 4 : ℝ) * W ρ * (A δ γ * Z γ))))
      = ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ ρ : Fin 4,
          (Q δ ρ * ((1 / 2 : ℝ) * V ρ * (A δ γ * U γ)) +
           Q δ ρ * ((1 / 4 : ℝ) * W ρ * (A δ γ * Z γ))) :=
        Finset.sum_congr rfl fun γ _ => Finset.sum_comm
    _ = ∑ δ : Fin 4, ∑ γ : Fin 4, ∑ ρ : Fin 4,
          (Q δ ρ * ((1 / 2 : ℝ) * V ρ * (A δ γ * U γ)) +
           Q δ ρ * ((1 / 4 : ℝ) * W ρ * (A δ γ * Z γ))) :=
        Finset.sum_comm
    _ = ∑ δ : Fin 4, ∑ ρ : Fin 4, ∑ γ : Fin 4,
          (Q δ ρ * ((1 / 2 : ℝ) * V ρ * (A δ γ * U γ)) +
           Q δ ρ * ((1 / 4 : ℝ) * W ρ * (A δ γ * Z γ))) :=
        Finset.sum_congr rfl fun δ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]

theorem fin4_quint_sum_T4a (L P : Fin 4 → ℝ) (C A : Fin 4 → Fin 4 → ℝ)
    (Q : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, L a * P b *
      (∑ γ : Fin 4, ∑ ρ : Fin 4, C γ ρ * (∑ δ : Fin 4, A ρ δ * Q δ a b))) =
    ∑ γ : Fin 4, ∑ ρ : Fin 4, C γ ρ *
      (∑ δ : Fin 4, A ρ δ * (∑ a : Fin 4, ∑ b : Fin 4, L a * P b * Q δ a b)) := by
  rw [fin4_quad_sum_T1 L P C (fun ρ a b => ∑ δ : Fin 4, A ρ δ * Q δ a b)]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun ρ _ => ?_
  congr 1
  have h1 : ∀ a b : Fin 4,
      L a * P b * (∑ δ : Fin 4, A ρ δ * Q δ a b) =
      ∑ δ : Fin 4, A ρ δ * (L a * P b * Q δ a b) := by
    intro a b
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ => by ring
  simp_rw [h1]
  calc (∑ a : Fin 4, ∑ b : Fin 4, ∑ δ : Fin 4, A ρ δ * (L a * P b * Q δ a b))
      = ∑ a : Fin 4, ∑ δ : Fin 4, ∑ b : Fin 4, A ρ δ * (L a * P b * Q δ a b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ δ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, A ρ δ * (L a * P b * Q δ a b) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

theorem incomingNullCone_form_and_inv {g : Spacetime4 → MetricTensor4} (ε : ℝ)
    (hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g) (hIn : HasIncomingFGQuadrupoleData g ε)
    (K_g : Spacetime4 → MetricTensor4) (B : Spacetime4 → Spacetime4)
    (hK_def : K_g = fun z => g z - minkowskiMetric)
    (hB_def : B = fun z => fin4Select 0 (dnShift K_g 0 z) (dnShift K_g 1 z) (dnShift K_g 2 z)) :
    (∀ z ∈ IncomingNullCone, dnAlpha K_g z = 0) ∧
    (∀ z ∈ IncomingNullCone, ∀ μ ν : Fin 4,
      K_g z μ ν = dnQvv K_g z * (dvCovec z μ * dvCovec z ν) -
        (dvCovec z μ * B z ν + B z μ * dvCovec z ν)) ∧
    (∀ z : Spacetime4, ∀ μ : Fin 4,
      (∑ κ : Fin 4, minkowskiMetric μ κ * dvCovec z κ) = -(1 / 2 : ℝ) * incomingNullGen z μ) ∧
    (∀ z : Spacetime4, ∀ μ : Fin 4,
      (∑ κ : Fin 4, minkowskiMetric μ κ * B z κ) = B z μ) ∧
    (∀ z ∈ SpatialNonzero, ∑ κ : Fin 4, incomingNullGen z κ * B z κ = 0) ∧
    (∀ z ∈ IncomingNullCone,
      dnQvv K_g z = B z 1 ^ 2 + B z 2 ^ 2 + B z 3 ^ 2 ∧
      ∀ γ δ : Fin 4,
        (g z)⁻¹ γ δ = minkowskiMetric γ δ -
          (1 / 2 : ℝ) * (incomingNullGen z γ * B z δ + B z γ * incomingNullGen z δ)) := by
  subst hK_def; subst hB_def
  let K_g : Spacetime4 → MetricTensor4 := fun z => g z - minkowskiMetric
  let B : Spacetime4 → Spacetime4 :=
    fun z => fin4Select 0 (dnShift K_g 0 z) (dnShift K_g 1 z) (dnShift K_g 2 z)
  have hK_pert := isVShiftDoubleNullLinearPerturbation_sub_minkowski (by norm_num : 1 ≤ 2) hgC2 hg
  have hAlpha_in0 : ∀ z ∈ IncomingNullCone, dnAlpha K_g z = 0 := by
    intro z hz
    have h1 := hIn.1 z hz
    have h2 := bilinearEval_minkowski_incoming_outgoing hz.1
    unfold dnAlpha bilinearEval at h1 h2 ⊢
    dsimp only [K_g]
    simp only [Matrix.sub_apply, Fin.sum_univ_four] at h1 h2 ⊢
    linarith
  have hSph_in0 : ∀ z ∈ IncomingNullCone, ∀ i j : Fin 3, dnSphereMat K_g i j z = 0 := by
    intro z hz i j
    have h1 := hIn.2.1 z hz i j
    unfold dnSphereMat bilinearEval at h1 ⊢
    dsimp only [K_g]
    simp only [Matrix.sub_apply, Fin.sum_univ_four] at h1 ⊢
    linarith
  have hB_tan : ∀ z ∈ SpatialNonzero, IsSphereTangentVec z (B z) :=
    fun z hz => ⟨rfl, dnShift_tangent K_g hz⟩
  have hK_in_form : ∀ z ∈ IncomingNullCone, ∀ μ ν : Fin 4,
      K_g z μ ν = dnQvv K_g z * (dvCovec z μ * dvCovec z ν) -
        (dvCovec z μ * B z ν + B z μ * dvCovec z ν) := by
    intro z hz μ ν
    have hz_cone := incomingNullCone_subset_selfSimilarDoubleCone hz
    have hfr := matrix_entry_eq_null_sphereProj_frame (M := K_g z) hz.1 (hK_pert.symm z hz_cone)
      (hK_pert.null_in z hz_cone) (hK_pert.orth_in z hz_cone) μ ν
    have hL0 : bilinearEval (K_g z) (incomingNullGen z) (outgoingNullGen z) = 0 := by
      have ha := hAlpha_in0 z hz; unfold dnAlpha at ha; linarith
    have hP0 : ∀ i j : Fin 3,
        bilinearEval (K_g z) (sphereProjVec i z) (sphereProjVec j z) = 0 :=
      fun i j => hSph_in0 z hz i j
    have hS_def : ∀ i : Fin 3,
        bilinearEval (K_g z) (outgoingNullGen z) (sphereProjVec i z) = -dnShift K_g i z := by
      intro i; unfold dnShift; ring
    rw [hfr, hL0, show bilinearEval (K_g z) (outgoingNullGen z) (outgoingNullGen z) =
      dnQvv K_g z from rfl]
    simp only [hP0, hS_def, mul_zero, zero_add]
    have hB_sel : ∀ κ : Fin 4,
        (∑ i : Fin 3, (if i.succ = κ then (1 : ℝ) else 0) * (-dnShift K_g i z)) = -B z κ := by
      intro κ
      fin_cases κ <;>
        simp [Fin.sum_univ_three, B, fin3_succ_two]
    have hsum_B :
        (∑ i : Fin 3,
          ((if i.succ = ν then (1 : ℝ) else 0) * dvCovec z μ +
            (if i.succ = μ then (1 : ℝ) else 0) * dvCovec z ν) * (-dnShift K_g i z)) =
        dvCovec z μ * (∑ i : Fin 3, (if i.succ = ν then (1 : ℝ) else 0) * (-dnShift K_g i z)) +
        dvCovec z ν * (∑ i : Fin 3, (if i.succ = μ then (1 : ℝ) else 0) * (-dnShift K_g i z)) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hsum_B, hB_sel ν, hB_sel μ]
    ring
  have heta_dv : ∀ z : Spacetime4, ∀ μ : Fin 4,
      (∑ κ : Fin 4, minkowskiMetric μ κ * dvCovec z κ) = -(1 / 2 : ℝ) * incomingNullGen z μ := by
    intro z μ
    have hm0 : minkowskiMetric 0 0 = -1 := rfl
    have hm1 : minkowskiMetric 1 1 = 1 := rfl
    have hm2 : minkowskiMetric 2 2 = 1 := rfl
    have hm3 : minkowskiMetric 3 3 = 1 := rfl
    have hmoff : ∀ a b : Fin 4, a ≠ b → minkowskiMetric a b = 0 :=
      fun _ _ hne => Matrix.diagonal_apply_ne _ hne
    fin_cases μ <;>
      (simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three, Fin.sum_univ_four,
         dvCovec, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
         incomingNullGen_zero, incomingNullGen_one, incomingNullGen_two, incomingNullGen_three]
       try rw [hm0]
       try rw [hm1]
       try rw [hm2]
       try rw [hm3]
       try rw [hmoff 0 1 (by decide), hmoff 0 2 (by decide), hmoff 0 3 (by decide)]
       try rw [hmoff 1 0 (by decide), hmoff 1 2 (by decide), hmoff 1 3 (by decide)]
       try rw [hmoff 2 0 (by decide), hmoff 2 1 (by decide), hmoff 2 3 (by decide)]
       try rw [hmoff 3 0 (by decide), hmoff 3 1 (by decide), hmoff 3 2 (by decide)]
       ring)
  have heta_Lm : ∀ z : Spacetime4, ∀ μ : Fin 4,
      (∑ κ : Fin 4, minkowskiMetric μ κ * incomingNullGen z κ) = -2 * dvCovec z μ := by
    intro z μ
    have hm0 : minkowskiMetric 0 0 = -1 := rfl
    have hm1 : minkowskiMetric 1 1 = 1 := rfl
    have hm2 : minkowskiMetric 2 2 = 1 := rfl
    have hm3 : minkowskiMetric 3 3 = 1 := rfl
    have hmoff : ∀ a b : Fin 4, a ≠ b → minkowskiMetric a b = 0 :=
      fun _ _ hne => Matrix.diagonal_apply_ne _ hne
    fin_cases μ <;>
      (simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three, Fin.sum_univ_four,
         dvCovec, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
         incomingNullGen_zero, incomingNullGen_one, incomingNullGen_two, incomingNullGen_three]
       try rw [hm0]
       try rw [hm1]
       try rw [hm2]
       try rw [hm3]
       try rw [hmoff 0 1 (by decide), hmoff 0 2 (by decide), hmoff 0 3 (by decide)]
       try rw [hmoff 1 0 (by decide), hmoff 1 2 (by decide), hmoff 1 3 (by decide)]
       try rw [hmoff 2 0 (by decide), hmoff 2 1 (by decide), hmoff 2 3 (by decide)]
       try rw [hmoff 3 0 (by decide), hmoff 3 1 (by decide), hmoff 3 2 (by decide)]
       ring)
  have heta_B : ∀ z : Spacetime4, ∀ μ : Fin 4,
      (∑ κ : Fin 4, minkowskiMetric μ κ * B z κ) = B z μ := by
    intro z μ
    have hm0 : minkowskiMetric 0 0 = -1 := rfl
    have hm1 : minkowskiMetric 1 1 = 1 := rfl
    have hm2 : minkowskiMetric 2 2 = 1 := rfl
    have hm3 : minkowskiMetric 3 3 = 1 := rfl
    have hmoff : ∀ a b : Fin 4, a ≠ b → minkowskiMetric a b = 0 :=
      fun _ _ hne => Matrix.diagonal_apply_ne _ hne
    fin_cases μ <;>
      (simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three, Fin.sum_univ_four,
         B, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
       try rw [hm0]
       try rw [hm1]
       try rw [hm2]
       try rw [hm3]
       try rw [hmoff 0 1 (by decide), hmoff 0 2 (by decide), hmoff 0 3 (by decide)]
       try rw [hmoff 1 0 (by decide), hmoff 1 2 (by decide), hmoff 1 3 (by decide)]
       try rw [hmoff 2 0 (by decide), hmoff 2 1 (by decide), hmoff 2 3 (by decide)]
       try rw [hmoff 3 0 (by decide), hmoff 3 1 (by decide), hmoff 3 2 (by decide)]
       ring)
  have hLm_B : ∀ z ∈ SpatialNonzero, ∑ κ : Fin 4, incomingNullGen z κ * B z κ = 0 := by
    intro z hz
    have ht := dnShift_tangent K_g hz
    simp only [Fin.sum_univ_four, B, fin4Select_zero, fin4Select_one, fin4Select_two,
      fin4Select_three, incomingNullGen_zero, incomingNullGen_one, incomingNullGen_two,
      incomingNullGen_three]
    calc 1 * 0 + (-z 1 / spatialRadius z) * dnShift K_g 0 z +
            (-z 2 / spatialRadius z) * dnShift K_g 1 z +
            (-z 3 / spatialRadius z) * dnShift K_g 2 z
        = -(z 1 * dnShift K_g 0 z + z 2 * dnShift K_g 1 z + z 3 * dnShift K_g 2 z) /
            spatialRadius z := by ring
      _ = 0 := by rw [ht, neg_zero, zero_div]
  have hA_in_eq : ∀ z ∈ IncomingNullCone,
      dnQvv K_g z = B z 1 ^ 2 + B z 2 ^ 2 + B z 3 ^ 2 ∧
      ∀ γ δ : Fin 4,
        (g z)⁻¹ γ δ = minkowskiMetric γ δ -
          (1 / 2 : ℝ) * (incomingNullGen z γ * B z δ + B z γ * incomingNullGen z δ) := by
    intro z hz
    have hz_cone := incomingNullCone_subset_selfSimilarDoubleCone hz
    let S : ℝ := B z 1 ^ 2 + B z 2 ^ 2 + B z 3 ^ 2
    let c_ll : ℝ := (1 / 4 : ℝ) * (S - dnQvv K_g z)
    let A_cand : MetricTensor4 := Matrix.of fun γ δ =>
      minkowskiMetric γ δ -
        (1 / 2 : ℝ) * (incomingNullGen z γ * B z δ + B z γ * incomingNullGen z δ) +
        c_ll * (incomingNullGen z γ * incomingNullGen z δ)
    have hdv_Lm : ∑ κ : Fin 4, dvCovec z κ * incomingNullGen z κ = 0 :=
      dvCovec_dot_incomingNullGen hz.1
    have hdv_B : ∑ κ : Fin 4, dvCovec z κ * B z κ = 0 :=
      dvCovec_dot_of_isSphereTangentVec (hB_tan z hz.1)
    have hB_Lm : ∑ κ : Fin 4, B z κ * incomingNullGen z κ = 0 := by
      simpa [mul_comm] using hLm_B z hz.1
    have hB_sq : ∑ κ : Fin 4, B z κ * B z κ = S := by
      simp [Fin.sum_univ_four, B, S]; ring
    have hdv_eta : ∀ ν : Fin 4,
        (∑ κ : Fin 4, dvCovec z κ * minkowskiMetric κ ν) = -(1 / 2 : ℝ) * incomingNullGen z ν := by
      intro ν
      calc (∑ κ : Fin 4, dvCovec z κ * minkowskiMetric κ ν)
          = ∑ κ : Fin 4, minkowskiMetric ν κ * dvCovec z κ :=
            Finset.sum_congr rfl fun κ _ => by rw [minkowskiMetric_isSymm.apply κ ν]; ring
        _ = -(1 / 2 : ℝ) * incomingNullGen z ν := heta_dv z ν
    have hB_eta : ∀ ν : Fin 4, (∑ κ : Fin 4, B z κ * minkowskiMetric κ ν) = B z ν := by
      intro ν
      calc (∑ κ : Fin 4, B z κ * minkowskiMetric κ ν)
          = ∑ κ : Fin 4, minkowskiMetric ν κ * B z κ :=
            Finset.sum_congr rfl fun κ _ => by rw [minkowskiMetric_isSymm.apply κ ν]; ring
        _ = B z ν := heta_B z ν
    have hGA : g z * A_cand = 1 := by
      ext μ ν
      have hg_val : ∀ κ : Fin 4, g z μ κ = minkowskiMetric μ κ + K_g z μ κ := by
        intro κ; dsimp only [K_g]; simp
      rw [Matrix.mul_apply]
      have hrew : (∑ κ : Fin 4, g z μ κ * A_cand κ ν) =
          (∑ κ : Fin 4, minkowskiMetric μ κ * minkowskiMetric κ ν) -
          (1 / 2 : ℝ) * B z ν * (∑ κ : Fin 4, minkowskiMetric μ κ * incomingNullGen z κ) -
          (1 / 2 : ℝ) * incomingNullGen z ν * (∑ κ : Fin 4, minkowskiMetric μ κ * B z κ) +
          c_ll * incomingNullGen z ν * (∑ κ : Fin 4, minkowskiMetric μ κ * incomingNullGen z κ) +
          dnQvv K_g z * dvCovec z μ * (∑ κ : Fin 4, dvCovec z κ * minkowskiMetric κ ν) -
          dvCovec z μ * (∑ κ : Fin 4, B z κ * minkowskiMetric κ ν) -
          B z μ * (∑ κ : Fin 4, dvCovec z κ * minkowskiMetric κ ν) +
          ((-(1 / 2 : ℝ) * dnQvv K_g z * dvCovec z μ * B z ν +
              (1 / 2 : ℝ) * B z μ * B z ν +
              c_ll * dnQvv K_g z * dvCovec z μ * incomingNullGen z ν -
              c_ll * B z μ * incomingNullGen z ν) *
            (∑ κ : Fin 4, dvCovec z κ * incomingNullGen z κ)) +
          ((-(1 / 2 : ℝ) * dnQvv K_g z * dvCovec z μ * incomingNullGen z ν +
              (1 / 2 : ℝ) * B z μ * incomingNullGen z ν) *
            (∑ κ : Fin 4, dvCovec z κ * B z κ)) +
          (((1 / 2 : ℝ) * dvCovec z μ * B z ν - c_ll * dvCovec z μ * incomingNullGen z ν) *
            (∑ κ : Fin 4, B z κ * incomingNullGen z κ)) +
          (1 / 2 : ℝ) * dvCovec z μ * incomingNullGen z ν * (∑ κ : Fin 4, B z κ * B z κ) := by
        simp only [hg_val, hK_in_form z hz, A_cand, Matrix.of_apply, Fin.sum_univ_four]
        ring
      have heta2 : (∑ κ : Fin 4, minkowskiMetric μ κ * minkowskiMetric κ ν) =
          (1 : MetricTensor4) μ ν := by
        rw [← Matrix.mul_apply, minkowskiMetric_mul_self]
      rw [hrew, heta2, heta_Lm z μ, heta_B z μ, hdv_eta ν, hB_eta ν,
        hdv_Lm, hdv_B, hB_Lm, hB_sq]
      dsimp only [c_ll]
      ring
    have hUnit : IsUnit (g z).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.1 z hz_cone).1.2.1)
    have hinv_eq : (g z)⁻¹ = A_cand := by
      calc (g z)⁻¹ = (g z)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (g z)⁻¹ * (g z * A_cand) := by rw [hGA]
        _ = ((g z)⁻¹ * g z) * A_cand := (Matrix.mul_assoc _ _ _).symm
        _ = A_cand := by rw [Matrix.nonsing_inv_mul (g z) hUnit, Matrix.one_mul]
    have heik := hg.2.2.2.1 z hz_cone
    rw [hinv_eq] at heik
    have hmink_du : bilinearEval minkowskiMetric (duCovec z) (duCovec z) = 0 := by
      simpa [minkowskiMetric_inv] using isVShiftDoubleNullVacuumMetric_minkowski.2.2.2.1 z hz_cone
    have hdu_Lm : dotProduct (duCovec z) (incomingNullGen z) = 1 := duCovec_dot_incomingNullGen hz.1
    have hdu_B : dotProduct (duCovec z) (B z) = 0 :=
      duCovec_dot_of_isSphereTangentVec (hB_tan z hz.1)
    have heik_eval : bilinearEval A_cand (duCovec z) (duCovec z) =
        bilinearEval minkowskiMetric (duCovec z) (duCovec z) -
          dotProduct (duCovec z) (incomingNullGen z) * dotProduct (duCovec z) (B z) +
          c_ll * dotProduct (duCovec z) (incomingNullGen z) ^ 2 := by
      unfold bilinearEval dotProduct
      simp only [A_cand, Matrix.of_apply, Fin.sum_univ_four]
      ring
    rw [heik_eval, hmink_du, hdu_Lm, hdu_B] at heik
    have hcll0 : c_ll = 0 := by linarith
    have hq_eq : dnQvv K_g z = S := by dsimp only [c_ll] at hcll0; linarith
    refine ⟨hq_eq, fun γ δ => ?_⟩
    rw [hinv_eq]
    simp [A_cand, hcll0]
  exact ⟨hAlpha_in0, hK_in_form, heta_dv, heta_B, hLm_B, hA_in_eq⟩

theorem ricci_incoming_proj_T3_eq_zero
    {g K_g : Spacetime4 → MetricTensor4} {B : Spacetime4 → Spacetime4}
    (hK_pert : IsVShiftDoubleNullLinearPerturbation 2 K_g)
    (hB_tan : ∀ z ∈ SpatialNonzero, IsSphereTangentVec z (B z))
    {x : Spacetime4} (hx_in : x ∈ IncomingNullCone) (hx_cone : x ∈ SelfSimilarDoubleCone)
    (i : Fin 3)
    (hA_x : ∀ γ δ : Fin 4, (g x)⁻¹ γ δ = minkowskiMetric γ δ -
      (1 / 2 : ℝ) * (incomingNullGen x γ * B x δ + B x γ * incomingNullGen x δ))
    (hK_sym_pd : ∀ μ ν σ : Fin 4, ∀ y ∈ SelfSimilarDoubleCone,
      partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) σ y =
        partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z ν μ) σ y)
    (hEuler2_x : ∀ μ ν σ : Fin 4,
      (∑ a : Fin 4, incomingNullGen x a *
        partialDerivWithin SelfSimilarDoubleCone
          (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) a) σ x) =
      partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) σ x)
    (hLm_rad0 : ∀ μ ν : Fin 4,
      (∑ a : Fin 4, incomingNullGen x a *
        partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y μ ν) a x) = 0)
    (hLL_ddK_x : ∀ δ b : Fin 4,
      (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
        partialDerivWithin SelfSimilarDoubleCone
          (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ) b x) = 0)
    (hLm_dK_x : ∀ δ γ : Fin 4,
      (∑ a : Fin 4, incomingNullGen x a *
        partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y δ a) γ x) =
      -dvCovec x δ * B x γ - 8 * dvCovec x δ * dvCovec x γ * dtWithin (dnAlpha K_g) x)
    (hPi_dv : (∑ b : Fin 4, sphereProjVec i x b * dvCovec x b) = 0) :
    let dA := fun y γ δ => (g y)⁻¹ γ δ - minkowskiMetric γ δ
    let pre := fun y δ μ ν => preChristoffelWithin SelfSimilarDoubleCone K_g y δ μ ν
    (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
      (∑ γ : Fin 4, ∑ δ : Fin 4,
        dA x γ δ *
          (partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
            partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x))) = 0 := by
  intro dA pre
  have hdK1 : ∀ μ ν σ : Fin 4,
      ContDiffOn ℝ 1 (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) σ)
        SelfSimilarDoubleCone :=
    fun μ ν σ => contDiffOn_partialDerivWithin_succ (n := 1) (hK_pert.cn μ ν) σ
  have hpre_diff : ∀ δ a b γ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
        partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x =
      (1 / 2 : ℝ) *
        (partialDerivWithin SelfSimilarDoubleCone
            (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ b) a) γ x -
          partialDerivWithin SelfSimilarDoubleCone
            (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a b) δ) γ x -
          partialDerivWithin SelfSimilarDoubleCone
            (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ γ) a) b x +
          partialDerivWithin SelfSimilarDoubleCone
            (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ) b x) := by
    intro δ a b γ
    dsimp only [pre]
    unfold preChristoffelWithin
    rw [partialDerivWithin_cone_const_mul_fn (1 / 2 : ℝ)
        (((hdK1 δ b a).add (hdK1 δ a b)).sub (hdK1 a b δ)) γ x hx_cone,
      partialDerivWithin_cone_sub_fn ((hdK1 δ b a).add (hdK1 δ a b)) (hdK1 a b δ) γ x hx_cone,
      partialDerivWithin_cone_add_fn (hdK1 δ b a) (hdK1 δ a b) γ x hx_cone,
      partialDerivWithin_cone_const_mul_fn (1 / 2 : ℝ)
        (((hdK1 δ γ a).add (hdK1 δ a γ)).sub (hdK1 a γ δ)) b x hx_cone,
      partialDerivWithin_cone_sub_fn ((hdK1 δ γ a).add (hdK1 δ a γ)) (hdK1 a γ δ) b x hx_cone,
      partialDerivWithin_cone_add_fn (hdK1 δ γ a) (hdK1 δ a γ) b x hx_cone,
      partialDerivWithin_cone_comm (hK_pert.cn δ a) b γ x hx_cone]
    ring
  have hdA_x : ∀ γ δ : Fin 4,
      dA x γ δ = -(1 / 2 : ℝ) * (incomingNullGen x γ * B x δ + B x γ * incomingNullGen x δ) := by
    intro γ δ; dsimp only [dA]; rw [hA_x γ δ]; ring
  have hddK_sym : ∀ μ ν α β : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone
        (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z ν μ) α) β x =
      partialDerivWithin SelfSimilarDoubleCone
        (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) α) β x := by
    intro μ ν α β
    exact partialDerivWithin_cone_congr (fun y hy => hK_sym_pd ν μ α y hy) hx_cone β
  have hpart1 : ∀ b γ : Fin 4,
      (∑ a : Fin 4, ∑ δ : Fin 4, incomingNullGen x a * incomingNullGen x δ *
        (partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
          partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x)) = 0 := by
    intro b γ
    refine fin4_double_sum_symm_antisym
      (S := fun a δ => incomingNullGen x a * incomingNullGen x δ)
      (A := fun a δ => partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
        partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x)
      (fun p q => mul_comm _ _) (fun p q => ?_)
    rw [hpre_diff p q b γ, hpre_diff q p b γ]
    ring
  have hpart2 : ∀ b δ : Fin 4,
      (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
        (partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
          partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x)) =
      -(1 / 2 : ℝ) *
        ((∑ a : Fin 4, incomingNullGen x a *
            partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z b a) δ x) +
         (∑ γ : Fin 4, incomingNullGen x γ *
            partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ γ) b x)) := by
    intro b δ
    simp only [hpre_diff]
    have s1 : (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
        partialDerivWithin SelfSimilarDoubleCone
          (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ b) a) γ x) = 0 := by
      have h1 : (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
          partialDerivWithin SelfSimilarDoubleCone
            (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ b) a) γ x) =
          ∑ γ : Fin 4, incomingNullGen x γ *
            (∑ a : Fin 4, incomingNullGen x a *
              partialDerivWithin SelfSimilarDoubleCone
                (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ b) a) γ x) := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1]; simp only [hEuler2_x δ b _]; exact hLm_rad0 δ b
    have s2 : (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
        partialDerivWithin SelfSimilarDoubleCone
          (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a b) δ) γ x) =
        ∑ a : Fin 4, incomingNullGen x a *
          partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z b a) δ x := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hc : ∀ γ : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone
            (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a b) δ) γ x =
          partialDerivWithin SelfSimilarDoubleCone
            (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a b) γ) δ x :=
        fun γ => partialDerivWithin_cone_comm (hK_pert.cn a b) δ γ x hx_cone
      have hf : (∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
          partialDerivWithin SelfSimilarDoubleCone
            (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a b) δ) γ x) =
          incomingNullGen x a * (∑ γ : Fin 4, incomingNullGen x γ *
            partialDerivWithin SelfSimilarDoubleCone
              (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a b) γ) δ x) := by
        simp only [hc, Fin.sum_univ_four]; ring
      rw [hf, hEuler2_x a b δ, hK_sym_pd a b δ x hx_cone]
    have s3 : (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
        partialDerivWithin SelfSimilarDoubleCone
          (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ γ) a) b x) =
        ∑ γ : Fin 4, incomingNullGen x γ *
          partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ γ) b x := by
      have hf : (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
          partialDerivWithin SelfSimilarDoubleCone
            (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ γ) a) b x) =
          ∑ γ : Fin 4, incomingNullGen x γ *
            (∑ a : Fin 4, incomingNullGen x a *
              partialDerivWithin SelfSimilarDoubleCone
                (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ γ) a) b x) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hf]; simp only [hEuler2_x δ _ b]
    have s4 : (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
        partialDerivWithin SelfSimilarDoubleCone
          (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ) b x) = 0 :=
      hLL_ddK_x δ b
    have hlin : (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
        ((1 / 2 : ℝ) *
          (partialDerivWithin SelfSimilarDoubleCone
              (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ b) a) γ x -
            partialDerivWithin SelfSimilarDoubleCone
              (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a b) δ) γ x -
            partialDerivWithin SelfSimilarDoubleCone
              (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ γ) a) b x +
            partialDerivWithin SelfSimilarDoubleCone
              (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ) b x))) =
        (1 / 2 : ℝ) * ((∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
            partialDerivWithin SelfSimilarDoubleCone
              (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ b) a) γ x) -
          (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
            partialDerivWithin SelfSimilarDoubleCone
              (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a b) δ) γ x) -
          (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
            partialDerivWithin SelfSimilarDoubleCone
              (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ γ) a) b x) +
          (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
            partialDerivWithin SelfSimilarDoubleCone
              (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ) b x)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hlin, s1, s2, s3, s4]; ring
  have hdecomp_T3 : (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
      (∑ γ : Fin 4, ∑ δ : Fin 4,
        dA x γ δ *
          (partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
            partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x))) =
      -(1 / 2 : ℝ) * (∑ b : Fin 4, ∑ δ : Fin 4, sphereProjVec i x b * B x δ *
        (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen x a * incomingNullGen x γ *
          (partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
            partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x))) -
      (1 / 2 : ℝ) * (∑ b : Fin 4, ∑ γ : Fin 4, sphereProjVec i x b * B x γ *
        (∑ a : Fin 4, ∑ δ : Fin 4, incomingNullGen x a * incomingNullGen x δ *
          (partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
            partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x))) := by
    simp only [hdA_x]
    exact fin4_quad_sum_dA (incomingNullGen x) (sphereProjVec i x) (B x)
      (fun δ a b γ => partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
        partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x)
  rw [hdecomp_T3]
  simp only [hpart1, hpart2, hLm_dK_x, mul_zero, Finset.sum_const_zero, sub_zero]
  have hB_dv : ∑ δ : Fin 4, B x δ * dvCovec x δ = 0 := by
    simpa [dotProduct, mul_comm] using dvCovec_dot_of_isSphereTangentVec (hB_tan x hx_in.1)
  have horth : (-(1 / 2 : ℝ) * ∑ b : Fin 4, ∑ δ : Fin 4, sphereProjVec i x b * B x δ *
      (-(1 / 2 : ℝ) *
        ((-dvCovec x b * B x δ - 8 * dvCovec x b * dvCovec x δ * dtWithin (dnAlpha K_g) x) +
         (-dvCovec x δ * B x b - 8 * dvCovec x δ * dvCovec x b * dtWithin (dnAlpha K_g) x)))) =
      -(1 / 4 : ℝ) * (∑ δ : Fin 4, B x δ ^ 2) * (∑ b : Fin 4, sphereProjVec i x b * dvCovec x b) -
      (1 / 4 : ℝ) * (∑ b : Fin 4, sphereProjVec i x b * B x b +
        16 * dtWithin (dnAlpha K_g) x * (∑ b : Fin 4, sphereProjVec i x b * dvCovec x b)) *
        (∑ δ : Fin 4, B x δ * dvCovec x δ) := by
    simp only [Fin.sum_univ_four]; ring
  rw [horth, hPi_dv, hB_dv]
  ring

/-- **Step 1 of Non-Perturbative Incoming-Cone Vanishing**:
any `C²` `v`-shift self-similar double-null vacuum metric `g` carrying incoming Fefferman–Graham
quadrupole seed data (`HasIncomingFGQuadrupoleData g ε`) agrees identically with flat Minkowski
spacetime (`g x = minkowskiMetric`) at every point `x ∈ IncomingNullCone`—without any smallness
assumption on `ε` or `g - η`. -/
theorem sub_minkowski_eq_zero_on_incomingNullCone {g : Spacetime4 → MetricTensor4} (ε : ℝ)
    (hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g) (hIn : HasIncomingFGQuadrupoleData g ε) :
    ∀ y ∈ IncomingNullCone, g y - minkowskiMetric = 0 := by
  let K_g : Spacetime4 → MetricTensor4 := fun z => g z - minkowskiMetric
  have hK_pert := isVShiftDoubleNullLinearPerturbation_sub_minkowski (by norm_num : 1 ≤ 2) hgC2 hg
  let B : Spacetime4 → Spacetime4 :=
    fun z => fin4Select 0 (dnShift K_g 0 z) (dnShift K_g 1 z) (dnShift K_g 2 z)
  have hB_tan : ∀ z ∈ SpatialNonzero, IsSphereTangentVec z (B z) :=
    fun z hz => ⟨rfl, dnShift_tangent K_g hz⟩
  obtain ⟨hAlpha_in0, hK_in_form, heta_dv, heta_B, hLm_B, hA_in_eq⟩ :=
    incomingNullCone_form_and_inv ε hgC2 hg hIn K_g B rfl rfl
  have hUnit_zero : ∀ x, x ∈ IncomingNullCone → x ∈ UnitRadiusDoubleConeSlice →
      ∀ i : Fin 3, dnShift K_g i x = 0 := by
    intro x hx_in hx_sl i
    have hx_cone := incomingNullCone_subset_selfSimilarDoubleCone hx_in
    have hr_x : spatialRadius x = 1 := by rw [spatialRadius, hx_sl.1, Real.sqrt_one]
    have hx0 : x 0 = -1 := by rw [hx_in.2, hr_x]
    have hLm_neg_x : ∀ a : Fin 4, incomingNullGen x a = -x a := by
      intro a
      fin_cases a <;>
        simp [hx0, hr_x, incomingNullGen_zero, incomingNullGen_one,
          incomingNullGen_two, incomingNullGen_three]
    have hKLm_all : ∀ δ : Fin 4, ∀ y ∈ SelfSimilarDoubleCone,
        (∑ a : Fin 4, K_g y δ a * incomingNullGen y a) =
          -4 * dvCovec y δ * dnAlpha K_g y := by
      intro δ y hy
      have hbil : (∑ a : Fin 4, K_g y δ a * incomingNullGen y a) =
          bilinearEval (K_g y) (Pi.single δ (1 : ℝ)) (incomingNullGen y) := by
        simp [bilinearEval, Pi.single_apply]
      rw [hbil]
      have hdec := spacetime4_eq_null_sphereProj_decomp hy.1 (Pi.single δ (1 : ℝ))
      conv_lhs => arg 2; rw [hdec]
      have hPL : ∀ m : Fin 3,
          bilinearEval (K_g y) (sphereProjVec m y) (incomingNullGen y) = 0 :=
        fun m => (bilinearEval_symm (hK_pert.symm y hy) _ _).trans (hK_pert.orth_in y hy m)
      have hLpLm : bilinearEval (K_g y) (outgoingNullGen y) (incomingNullGen y) =
          -4 * dnAlpha K_g y := by
        rw [bilinearEval_symm (hK_pert.symm y hy)]
        unfold dnAlpha; ring
      have hdv_s : dotProduct (dvCovec y) (Pi.single δ (1 : ℝ)) = dvCovec y δ := by
        simp [dotProduct, Pi.single_apply]
      have hLL0 : bilinearEval (K_g y) (incomingNullGen y) (incomingNullGen y) = 0 :=
        hK_pert.null_in y hy
      simp only [bilinearEval_add_left, bilinearEval_smul_left, bilinearEval_fin3_sum_left,
        hLL0, hPL, hLpLm, hdv_s, mul_zero, zero_add, add_zero, Finset.sum_const_zero]
      ring
    have hdv_c1 : ∀ δ : Fin 4, ContDiffOn ℝ 1 (fun y => dvCovec y δ) SelfSimilarDoubleCone := by
      intro δ
      fin_cases δ
      · simp only [fin4_mk_zero, dvCovec, fin4Select_zero]; exact contDiffOn_const
      · simp only [fin4_mk_one, dvCovec, fin4Select_one]
        exact (contDiffOn_coord 1 1).div (contDiffOn_const.mul (contDiffOn_spatialRadius 1))
          fun y hy => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hy.1))
      · simp only [fin4_mk_two, dvCovec, fin4Select_two]
        exact (contDiffOn_coord 1 2).div (contDiffOn_const.mul (contDiffOn_spatialRadius 1))
          fun y hy => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hy.1))
      · simp only [fin4_mk_three, dvCovec, fin4Select_three]
        exact (contDiffOn_coord 1 3).div (contDiffOn_const.mul (contDiffOn_spatialRadius 1))
          fun y hy => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hy.1))
    have hLm_dK_x : ∀ δ γ : Fin 4,
        (∑ a : Fin 4, incomingNullGen x a *
          partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y δ a) γ x) =
        -dvCovec x δ * B x γ - 8 * dvCovec x δ * dvCovec x γ * dtWithin (dnAlpha K_g) x := by
      intro δ γ
      have hK1 : ∀ a : Fin 4, ContDiffOn ℝ 1 (fun y => K_g y δ a) SelfSimilarDoubleCone :=
        fun a => (hK_pert.cn δ a).of_le (by norm_num)
      have hA1 : ContDiffOn ℝ 1 (dnAlpha K_g) SelfSimilarDoubleCone :=
        (contDiffOn_dnAlpha hK_pert.cn).of_le (by norm_num)
      have hlhs : partialDerivWithin SelfSimilarDoubleCone
          (fun y => ∑ a : Fin 4, K_g y δ a * incomingNullGen y a) γ x =
          (∑ a : Fin 4, incomingNullGen x a *
            partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y δ a) γ x) +
          (∑ a : Fin 4, K_g x δ a *
            partialDerivWithin SelfSimilarDoubleCone (fun y => incomingNullGen y a) γ x) := by
        rw [partialDerivWithin_cone_fin4_sum_fn
          (fun a => (hK1 a).mul (contDiffOn_incomingNullGen 1 a)) γ x hx_cone]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [partialDerivWithin_cone_mul_fn (hK1 a) (contDiffOn_incomingNullGen 1 a) γ x hx_cone]
        ring
      have hrhs : partialDerivWithin SelfSimilarDoubleCone
          (fun y => (-4 * dvCovec y δ) * dnAlpha K_g y) γ x =
          -8 * dvCovec x δ * dvCovec x γ * dtWithin (dnAlpha K_g) x := by
        rw [partialDerivWithin_cone_mul_fn (contDiffOn_const.mul (hdv_c1 δ)) hA1 γ x hx_cone,
          hAlpha_in0 x hx_in, mul_zero, zero_add,
          (partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
            hA1 hAlpha_in0 hx_in).2.2.2 γ]
        ring
      have hcongr := partialDerivWithin_cone_congr
        (fun y hy => hKLm_all δ y hy) hx_cone γ
      have hK_dLm : (∑ a : Fin 4, K_g x δ a *
          partialDerivWithin SelfSimilarDoubleCone (fun y => incomingNullGen y a) γ x) =
          dvCovec x δ * B x γ := by
        simp only [hK_in_form x hx_in δ _, partialDerivWithin_incomingNullGen_eq _ γ x hx_cone,
          hr_x, div_one]
        have hs_sym : ∀ a b : Fin 3, sphereProjVec a x b.succ = sphereProjVec b x a.succ := by
          intro a b
          rw [sphereProjVec_succ, sphereProjVec_succ]
          by_cases h : b = a
          · subst h; ring
          · have h' : a ≠ b := fun h1 => h h1.symm
            simp [h, h', mul_comm]
        fin_cases γ
        · simp [B]
        · have hdv0 := dvCovec_dot_of_isSphereTangentVec (isSphereTangentVec_sphereProjVec 0 hx_in.1)
          have hBP0 : B x 1 * sphereProjVec 0 x 1 + B x 2 * sphereProjVec 0 x 2 +
              B x 3 * sphereProjVec 0 x 3 = B x 1 := by
            have hb := spatial_sphereTangent_eq_sum_sphereProjVec hx_in.1 (hB_tan x hx_in.1)
            have hb1 := congrFun hb ((0 : Fin 3).succ)
            simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb1
            rw [hs_sym 1 0, hs_sym 2 0] at hb1
            simp only [fin3_succ_zero, fin3_succ_one, fin3_succ_two] at hb1
            exact hb1.symm
          simp only [fin4_mk_one, fin4Select_one, dotProduct, Fin.sum_univ_four,
            sphereProjVec_zero, neg_zero, mul_zero, zero_add] at hdv0 ⊢
          linear_combination
            (B x δ - dnQvv K_g x * dvCovec x δ) * hdv0 + dvCovec x δ * hBP0
        · have hdv1 := dvCovec_dot_of_isSphereTangentVec (isSphereTangentVec_sphereProjVec 1 hx_in.1)
          have hBP1 : B x 1 * sphereProjVec 1 x 1 + B x 2 * sphereProjVec 1 x 2 +
              B x 3 * sphereProjVec 1 x 3 = B x 2 := by
            have hb := spatial_sphereTangent_eq_sum_sphereProjVec hx_in.1 (hB_tan x hx_in.1)
            have hb2 := congrFun hb ((1 : Fin 3).succ)
            simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb2
            rw [hs_sym 0 1, hs_sym 2 1] at hb2
            simp only [fin3_succ_zero, fin3_succ_one, fin3_succ_two] at hb2
            exact hb2.symm
          simp only [fin4_mk_two, fin4Select_two, dotProduct, Fin.sum_univ_four,
            sphereProjVec_zero, neg_zero, mul_zero, zero_add] at hdv1 ⊢
          linear_combination
            (B x δ - dnQvv K_g x * dvCovec x δ) * hdv1 + dvCovec x δ * hBP1
        · have hdv2 := dvCovec_dot_of_isSphereTangentVec (isSphereTangentVec_sphereProjVec 2 hx_in.1)
          have hBP2 : B x 1 * sphereProjVec 2 x 1 + B x 2 * sphereProjVec 2 x 2 +
              B x 3 * sphereProjVec 2 x 3 = B x 3 := by
            have hb := spatial_sphereTangent_eq_sum_sphereProjVec hx_in.1 (hB_tan x hx_in.1)
            have hb3 := congrFun hb ((2 : Fin 3).succ)
            simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb3
            rw [hs_sym 0 2, hs_sym 1 2] at hb3
            simp only [fin3_succ_zero, fin3_succ_one, fin3_succ_two] at hb3
            exact hb3.symm
          simp only [fin4_mk_three, fin4Select_three, dotProduct, Fin.sum_univ_four,
            sphereProjVec_zero, neg_zero, mul_zero, zero_add] at hdv2 ⊢
          linear_combination
            (B x δ - dnQvv K_g x * dvCovec x δ) * hdv2 + dvCovec x δ * hBP2
      linarith [hcongr, hlhs, hrhs, hK_dLm]
    have hLm_rad0 : ∀ μ ν : Fin 4,
        (∑ a : Fin 4, incomingNullGen x a *
          partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y μ ν) a x) = 0 := by
      intro μ ν
      have heu := isZeroHomogOnCone_entry_of_perturbation hK_pert μ ν x hx_cone
      have hneg : (∑ a : Fin 4, incomingNullGen x a *
          partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y μ ν) a x) =
          -(∑ a : Fin 4, x a *
            partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y μ ν) a x) := by
        simp only [hLm_neg_x, Fin.sum_univ_four]; ring
      rw [hneg, heu, neg_zero]
    have hK_sym_pd : ∀ μ ν σ : Fin 4, ∀ y ∈ SelfSimilarDoubleCone,
        partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) σ y =
          partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z ν μ) σ y :=
      fun μ ν σ y hy => partialDerivWithin_cone_congr
        (fun z hz => show K_g z μ ν = K_g z ν μ from (hK_pert.symm z hz).apply ν μ) hy σ
    have hLm_pre : ∀ δ γ : Fin 4,
        (∑ a : Fin 4, incomingNullGen x a *
          preChristoffelWithin SelfSimilarDoubleCone K_g x δ a γ) =
        (1 / 2 : ℝ) * (dvCovec x γ * B x δ - dvCovec x δ * B x γ) := by
      intro δ γ
      have hrew : (∑ a : Fin 4, incomingNullGen x a *
            preChristoffelWithin SelfSimilarDoubleCone K_g x δ a γ) =
          (1 / 2 : ℝ) *
            ((∑ a : Fin 4, incomingNullGen x a *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y δ γ) a x) +
             (∑ a : Fin 4, incomingNullGen x a *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y δ a) γ x) -
             (∑ a : Fin 4, incomingNullGen x a *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y γ a) δ x)) := by
        unfold preChristoffelWithin
        have hsym : ∀ a : Fin 4,
            partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y a γ) δ x =
              partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y γ a) δ x :=
          fun a => hK_sym_pd a γ δ x hx_cone
        simp only [hsym, Fin.sum_univ_four]; ring
      rw [hrew, hLm_rad0 δ γ, hLm_dK_x δ γ, hLm_dK_x γ δ]
      ring
    have hPi_dv : ∑ b : Fin 4, sphereProjVec i x b * dvCovec x b = 0 := by
      simpa [dotProduct, mul_comm] using
        dvCovec_dot_of_isSphereTangentVec (isSphereTangentVec_sphereProjVec i hx_in.1)
    have hPi_B : ∑ b : Fin 4, sphereProjVec i x b * B x b = B x i.succ := by
      have hb := spatial_sphereTangent_eq_sum_sphereProjVec hx_in.1 (hB_tan x hx_in.1)
      have hbi := congrFun hb i.succ
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbi
      have hsymP : ∀ j : Fin 3, sphereProjVec j x i.succ = sphereProjVec i x j.succ := by
        intro j; simp only [sphereProjVec_succ, eq_comm]; ring
      simp only [hsymP] at hbi
      dsimp at hbi
      simp only [Fin.sum_univ_four, sphereProjVec_zero, zero_mul, zero_add]
      linarith
    have hLm_Pi_pre : ∀ δ : Fin 4,
        (∑ a : Fin 4, ∑ b : Fin 4,
          incomingNullGen x a * sphereProjVec i x b *
            preChristoffelWithin SelfSimilarDoubleCone K_g x δ a b) =
        -(1 / 2 : ℝ) * B x i.succ * dvCovec x δ := by
      intro δ
      have hswap : (∑ a : Fin 4, ∑ b : Fin 4,
            incomingNullGen x a * sphereProjVec i x b *
              preChristoffelWithin SelfSimilarDoubleCone K_g x δ a b) =
          ∑ b : Fin 4, sphereProjVec i x b *
            (∑ a : Fin 4, incomingNullGen x a *
              preChristoffelWithin SelfSimilarDoubleCone K_g x δ a b) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hswap]
      simp only [hLm_pre δ _]
      calc (∑ b : Fin 4, sphereProjVec i x b *
              ((1 / 2 : ℝ) * (dvCovec x b * B x δ - dvCovec x δ * B x b)))
          = (1 / 2 : ℝ) * B x δ * (∑ b : Fin 4, sphereProjVec i x b * dvCovec x b) -
              (1 / 2 : ℝ) * dvCovec x δ * (∑ b : Fin 4, sphereProjVec i x b * B x b) := by
            simp only [Fin.sum_univ_four]; ring
        _ = -(1 / 2 : ℝ) * B x i.succ * dvCovec x δ := by
            rw [hPi_dv, hPi_B]; ring
    have hLL_dK_all : ∀ σ : Fin 4, ∀ y ∈ SelfSimilarDoubleCone,
        (∑ a : Fin 4, ∑ γ : Fin 4,
          incomingNullGen y a * incomingNullGen y γ *
            partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) σ y) = 0 := by
      intro σ y hy
      have hnull_all : ∀ z ∈ SelfSimilarDoubleCone,
          (∑ a : Fin 4, ∑ γ : Fin 4, incomingNullGen z a * incomingNullGen z γ * K_g z a γ) = 0 := by
        intro z hz
        have hn := hK_pert.null_in z hz
        unfold bilinearEval at hn
        simp only [Fin.sum_univ_four] at hn ⊢
        linarith
      have hpd0 : partialDerivWithin SelfSimilarDoubleCone
          (fun z => ∑ a : Fin 4, ∑ γ : Fin 4,
            incomingNullGen z a * incomingNullGen z γ * K_g z a γ) σ y = 0 := by
        rw [partialDerivWithin_cone_congr hnull_all hy σ, partialDerivWithin_const]
      have hK1 : ∀ a γ : Fin 4, ContDiffOn ℝ 1 (fun z => K_g z a γ) SelfSimilarDoubleCone :=
        fun a γ => (hK_pert.cn a γ).of_le (by norm_num)
      have hL1 : ∀ a : Fin 4, ContDiffOn ℝ 1 (fun z => incomingNullGen z a) SelfSimilarDoubleCone :=
        contDiffOn_incomingNullGen 1
      rw [partialDerivWithin_cone_fin4_sum_fn
        (fun a => ContDiffOn.sum fun γ _ => ((hL1 a).mul (hL1 γ)).mul (hK1 a γ)) σ y hy] at hpd0
      have hexp : ∀ a : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => ∑ γ : Fin 4, incomingNullGen z a * incomingNullGen z γ * K_g z a γ) σ y =
          ∑ γ : Fin 4,
            ((partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) σ y *
                incomingNullGen y γ +
              incomingNullGen y a *
                partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z γ) σ y) *
              K_g y a γ +
             (incomingNullGen y a * incomingNullGen y γ) *
               partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) σ y) := by
        intro a
        rw [partialDerivWithin_cone_fin4_sum_fn
          (fun γ => ((hL1 a).mul (hL1 γ)).mul (hK1 a γ)) σ y hy]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [partialDerivWithin_cone_mul_fn ((hL1 a).mul (hL1 γ)) (hK1 a γ) σ y hy,
          partialDerivWithin_cone_mul_fn (hL1 a) (hL1 γ) σ y hy]
      simp only [hexp] at hpd0
      have hrem0 : (∑ a : Fin 4, ∑ γ : Fin 4,
          (partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) σ y *
              incomingNullGen y γ +
            incomingNullGen y a *
              partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z γ) σ y) *
            K_g y a γ) = 0 := by
        have hsymK : ∀ a γ : Fin 4, K_g y γ a = K_g y a γ :=
          fun a γ => (hK_pert.symm y hy).apply a γ
        have hfold : (∑ a : Fin 4, ∑ γ : Fin 4,
            (partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) σ y *
                incomingNullGen y γ +
              incomingNullGen y a *
                partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z γ) σ y) *
              K_g y a γ) =
            2 * ∑ a : Fin 4,
              partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) σ y *
                (∑ γ : Fin 4, K_g y a γ * incomingNullGen y γ) := by
          simp only [Fin.sum_univ_four]
          rw [hsymK 1 0, hsymK 2 0, hsymK 2 1, hsymK 3 0, hsymK 3 1, hsymK 3 2]
          ring
        rw [hfold]
        simp only [hKLm_all _ y hy]
        have hfactor : 2 * (∑ a : Fin 4,
            partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) σ y *
              (-4 * dvCovec y a * dnAlpha K_g y)) =
            (-8 * dnAlpha K_g y) *
              (∑ a : Fin 4,
                partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) σ y *
                  dvCovec y a) := by
          simp only [Fin.sum_univ_four]; ring
        rw [hfactor, sum_partialDerivWithin_incomingNullGen_mul_dvCovec_eq_zero hy σ, mul_zero]
      have hsplit : (∑ a : Fin 4, ∑ γ : Fin 4,
          ((partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) σ y *
              incomingNullGen y γ +
            incomingNullGen y a *
              partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z γ) σ y) *
            K_g y a γ +
           (incomingNullGen y a * incomingNullGen y γ) *
             partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) σ y)) =
          (∑ a : Fin 4, ∑ γ : Fin 4,
            (partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) σ y *
                incomingNullGen y γ +
              incomingNullGen y a *
                partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z γ) σ y) *
              K_g y a γ) +
          (∑ a : Fin 4, ∑ γ : Fin 4,
            incomingNullGen y a * incomingNullGen y γ *
              partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) σ y) := by
        simp only [Fin.sum_univ_four]; ring
      linarith [hpd0, hrem0, hsplit]
    have hLL_ddK_x : ∀ δ b : Fin 4,
        (∑ a : Fin 4, ∑ γ : Fin 4,
          incomingNullGen x a * incomingNullGen x γ *
            partialDerivWithin SelfSimilarDoubleCone
              (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ) b x) = 0 := by
      intro δ b
      have hpd0 : partialDerivWithin SelfSimilarDoubleCone
          (fun y => ∑ a : Fin 4, ∑ γ : Fin 4,
            incomingNullGen y a * incomingNullGen y γ *
              partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ y) b x = 0 := by
        rw [partialDerivWithin_cone_congr (hLL_dK_all δ) hx_cone b, partialDerivWithin_const]
      have hdK1 : ∀ a γ : Fin 4,
          ContDiffOn ℝ 1 (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ)
            SelfSimilarDoubleCone :=
        fun a γ => contDiffOn_partialDerivWithin_succ (n := 1) (hK_pert.cn a γ) δ
      have hL1 : ∀ a : Fin 4, ContDiffOn ℝ 1 (fun z => incomingNullGen z a) SelfSimilarDoubleCone :=
        contDiffOn_incomingNullGen 1
      rw [partialDerivWithin_cone_fin4_sum_fn
        (fun a => ContDiffOn.sum fun γ _ => ((hL1 a).mul (hL1 γ)).mul (hdK1 a γ)) b x hx_cone] at hpd0
      have hexp : ∀ a : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone
            (fun y => ∑ γ : Fin 4, incomingNullGen y a * incomingNullGen y γ *
              partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ y) b x =
          ∑ γ : Fin 4,
            ((partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) b x *
                incomingNullGen x γ +
              incomingNullGen x a *
                partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z γ) b x) *
              partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ x +
             (incomingNullGen x a * incomingNullGen x γ) *
               partialDerivWithin SelfSimilarDoubleCone
                 (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ) b x) := by
        intro a
        rw [partialDerivWithin_cone_fin4_sum_fn
          (fun γ => ((hL1 a).mul (hL1 γ)).mul (hdK1 a γ)) b x hx_cone]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [partialDerivWithin_cone_mul_fn ((hL1 a).mul (hL1 γ)) (hdK1 a γ) b x hx_cone,
          partialDerivWithin_cone_mul_fn (hL1 a) (hL1 γ) b x hx_cone]
      simp only [hexp] at hpd0
      have hrem0 : (∑ a : Fin 4, ∑ γ : Fin 4,
          (partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) b x *
              incomingNullGen x γ +
            incomingNullGen x a *
              partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z γ) b x) *
            partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ x) = 0 := by
        have hsym_dK : ∀ a γ : Fin 4,
            partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z γ a) δ x =
              partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ x :=
          fun a γ => hK_sym_pd γ a δ x hx_cone
        have hfold : (∑ a : Fin 4, ∑ γ : Fin 4,
            (partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) b x *
                incomingNullGen x γ +
              incomingNullGen x a *
                partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z γ) b x) *
              partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ x) =
            2 * ∑ a : Fin 4,
              partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) b x *
                (∑ γ : Fin 4, incomingNullGen x γ *
                  partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ x) := by
          simp only [Fin.sum_univ_four]
          rw [hsym_dK 1 0, hsym_dK 2 0, hsym_dK 2 1, hsym_dK 3 0, hsym_dK 3 1, hsym_dK 3 2]
          ring
        rw [hfold]
        simp only [hLm_dK_x _ δ]
        have hfactor : 2 * (∑ a : Fin 4,
            partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) b x *
              (-dvCovec x a * B x δ - 8 * dvCovec x a * dvCovec x δ * dtWithin (dnAlpha K_g) x)) =
            (-2 * B x δ - 16 * dvCovec x δ * dtWithin (dnAlpha K_g) x) *
              (∑ a : Fin 4,
                partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) b x *
                  dvCovec x a) := by
          simp only [Fin.sum_univ_four]; ring
        rw [hfactor, sum_partialDerivWithin_incomingNullGen_mul_dvCovec_eq_zero hx_cone b, mul_zero]
      have hsplit : (∑ a : Fin 4, ∑ γ : Fin 4,
          ((partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) b x *
              incomingNullGen x γ +
            incomingNullGen x a *
              partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z γ) b x) *
            partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ x +
           (incomingNullGen x a * incomingNullGen x γ) *
             partialDerivWithin SelfSimilarDoubleCone
               (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ) b x)) =
          (∑ a : Fin 4, ∑ γ : Fin 4,
            (partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z a) b x *
                incomingNullGen x γ +
              incomingNullGen x a *
                partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z γ) b x) *
              partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ x) +
          (∑ a : Fin 4, ∑ γ : Fin 4,
            incomingNullGen x a * incomingNullGen x γ *
              partialDerivWithin SelfSimilarDoubleCone
                (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z a γ) δ) b x) := by
        simp only [Fin.sum_univ_four]; ring
      linarith [hpd0, hrem0, hsplit]
    have hEuler2_x : ∀ μ ν σ : Fin 4,
        (∑ a : Fin 4, incomingNullGen x a *
          partialDerivWithin SelfSimilarDoubleCone
            (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) a) σ x) =
        partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) σ x := by
      intro μ ν σ
      have heu_all : ∀ y ∈ SelfSimilarDoubleCone,
          (∑ a : Fin 4, y a *
            partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) a y) = 0 :=
        isZeroHomogOnCone_entry_of_perturbation hK_pert μ ν
      have hpd0 : partialDerivWithin SelfSimilarDoubleCone
          (fun y => ∑ a : Fin 4, y a *
            partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) a y) σ x = 0 := by
        rw [partialDerivWithin_cone_congr heu_all hx_cone σ, partialDerivWithin_const]
      have hdK1 : ∀ a : Fin 4,
          ContDiffOn ℝ 1 (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) a)
            SelfSimilarDoubleCone :=
        fun a => contDiffOn_partialDerivWithin_succ (n := 1) (hK_pert.cn μ ν) a
      rw [partialDerivWithin_cone_fin4_sum_fn
        (fun a => (contDiffOn_coord 1 a).mul (hdK1 a)) σ x hx_cone] at hpd0
      have hterm : ∀ a : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone
            (fun y => y a * partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) a y) σ x =
          (if σ = a then (1 : ℝ) else 0) *
            partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) a x +
          (-incomingNullGen x a) *
            partialDerivWithin SelfSimilarDoubleCone
              (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) a) σ x := by
        intro a
        rw [partialDerivWithin_cone_mul_fn (contDiffOn_coord 1 a) (hdK1 a) σ x hx_cone,
          partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone x hx_cone) a σ,
          hLm_neg_x a, neg_neg]
      simp only [hterm, Fin.sum_univ_four, Fin.isValue] at hpd0 ⊢
      fin_cases σ <;> simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
        Fin.isValue, Fin.reduceEq, ↓reduceIte] at hpd0 ⊢ <;> linarith
    let dA := fun y γ δ => (g y)⁻¹ γ δ - minkowskiMetric γ δ
    let pre := fun y δ μ ν => preChristoffelWithin SelfSimilarDoubleCone K_g y δ μ ν
    have hA_x := (hA_in_eq x hx_in).2
    have hAdv_x : ∀ ν : Fin 4, (∑ δ : Fin 4, (g x)⁻¹ ν δ * dvCovec x δ) =
        -(1 / 2 : ℝ) * incomingNullGen x ν := by
      intro ν
      simp only [hA_x ν _]
      have h1 := heta_dv x ν
      have h2 := dvCovec_dot_incomingNullGen hx_in.1
      have h3 := dvCovec_dot_of_isSphereTangentVec (hB_tan x hx_in.1)
      unfold dotProduct at h2 h3
      simp only [Fin.sum_univ_four] at h1 h2 h3 ⊢
      linear_combination h1 - (1 / 2 : ℝ) * incomingNullGen x ν * h3 - (1 / 2 : ℝ) * B x ν * h2
    have hAB_x : ∀ ρ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ ρ σ * B x σ) =
        B x ρ - (1 / 2 : ℝ) * (B x 1 ^ 2 + B x 2 ^ 2 + B x 3 ^ 2) * incomingNullGen x ρ := by
      intro ρ
      simp only [hA_x ρ _]
      have h1 := heta_B x ρ
      have h2 := hLm_B x hx_in.1
      simp only [Fin.sum_univ_four, B, fin4Select_zero, fin4Select_one, fin4Select_two,
        fin4Select_three] at h1 h2 ⊢
      linear_combination h1 - (1 / 2 : ℝ) * B x ρ * h2
    have hT1 : (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
        (∑ γ : Fin 4, ∑ δ : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x * pre x δ a b)) = 0 := by
      have hfac : (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
          (∑ γ : Fin 4, ∑ δ : Fin 4,
            partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x * pre x δ a b)) =
          ∑ γ : Fin 4, ∑ δ : Fin 4,
            partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x *
              (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b * pre x δ a b) :=
        fin4_quad_sum_T1 (incomingNullGen x) (sphereProjVec i x)
          (fun γ δ => partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x)
          (pre x)
      rw [hfac]
      simp only [show ∀ δ, (∑ a : Fin 4, ∑ b : Fin 4,
        incomingNullGen x a * sphereProjVec i x b * pre x δ a b) =
        -(1 / 2 : ℝ) * B x i.succ * dvCovec x δ from hLm_Pi_pre]
      have hpd_dA : ∀ γ δ : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x =
          -∑ μ : Fin 4, ∑ ν : Fin 4,
            (g x)⁻¹ γ μ *
              partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y μ ν) γ x *
              (g x)⁻¹ ν δ := by
        intro γ δ
        dsimp only [dA]
        rw [partialDerivWithin_cone_sub_fn
          ((contDiffOn_metric_inv_of_vacuum hgC2 hg γ δ).of_le (by norm_num))
          contDiffOn_const γ x hx_cone,
          partialDerivWithin_const, sub_zero]
        exact partialDerivWithin_metric_inv_of_vacuum
          (fun μ ν => (hgC2 μ ν).of_le (by norm_num)) hg hx_cone γ δ γ
      have hdiv_A : (∑ γ : Fin 4, ∑ δ : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x * dvCovec x δ) = 0 := by
        simp only [hpd_dA]
        have hstep1 : (∑ γ : Fin 4, ∑ δ : Fin 4,
            (-∑ μ : Fin 4, ∑ ν : Fin 4,
              (g x)⁻¹ γ μ *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y μ ν) γ x *
                (g x)⁻¹ ν δ) * dvCovec x δ) =
            -∑ γ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (g x)⁻¹ γ μ *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y μ ν) γ x *
                (∑ δ : Fin 4, (g x)⁻¹ ν δ * dvCovec x δ) := by
          simp only [Fin.sum_univ_four]; ring
        rw [hstep1]
        simp only [hAdv_x]
        simp only [hA_x]
        have hstep2 : (-∑ γ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            (minkowskiMetric γ μ -
              (1 / 2 : ℝ) * (incomingNullGen x γ * B x μ + B x γ * incomingNullGen x μ)) *
            partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y μ ν) γ x *
            (-(1 / 2 : ℝ) * incomingNullGen x ν)) =
            (1 / 2 : ℝ) * (∑ γ : Fin 4, ∑ μ : Fin 4, minkowskiMetric γ μ *
              (∑ ν : Fin 4, incomingNullGen x ν *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y μ ν) γ x)) -
            (1 / 4 : ℝ) * (∑ μ : Fin 4, ∑ ν : Fin 4, B x μ * incomingNullGen x ν *
              (∑ γ : Fin 4, incomingNullGen x γ *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y μ ν) γ x)) -
            (1 / 4 : ℝ) * (∑ γ : Fin 4, B x γ *
              (∑ μ : Fin 4, ∑ ν : Fin 4, incomingNullGen x μ * incomingNullGen x ν *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K_g y μ ν) γ x)) := by
          simp only [Fin.sum_univ_four]; ring
        rw [hstep2]
        simp only [hLm_rad0, hLL_dK_all _ x hx_cone, hLm_dK_x, mul_zero, Finset.sum_const_zero,
          sub_zero]
        have heta_orth : (∑ γ : Fin 4, ∑ μ : Fin 4, minkowskiMetric γ μ *
            (-dvCovec x μ * B x γ - 8 * dvCovec x μ * dvCovec x γ * dtWithin (dnAlpha K_g) x)) =
            -(∑ γ : Fin 4, B x γ * (∑ μ : Fin 4, minkowskiMetric γ μ * dvCovec x μ)) -
            8 * dtWithin (dnAlpha K_g) x *
              (∑ γ : Fin 4, dvCovec x γ * (∑ μ : Fin 4, minkowskiMetric γ μ * dvCovec x μ)) := by
          simp only [Fin.sum_univ_four]; ring
        rw [heta_orth]
        simp only [heta_dv x]
        have h1 := hLm_B x hx_in.1
        have h2 := dvCovec_dot_incomingNullGen hx_in.1
        unfold dotProduct at h2
        simp only [Fin.sum_univ_four] at h1 h2 ⊢
        linear_combination (1 / 4 : ℝ) * h1 + 2 * dtWithin (dnAlpha K_g) x * h2
      calc (∑ γ : Fin 4, ∑ δ : Fin 4,
              partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x *
                (-(1 / 2 : ℝ) * B x i.succ * dvCovec x δ))
          = (-(1 / 2 : ℝ) * B x i.succ) *
              (∑ γ : Fin 4, ∑ δ : Fin 4,
                partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x * dvCovec x δ) := by
            simp only [Fin.sum_univ_four]; ring
        _ = 0 := by rw [hdiv_A, mul_zero]
    have hT2 : (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
        (∑ γ : Fin 4, ∑ δ : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) b x * pre x δ a γ)) = 0 := by
      have hfac : (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
          (∑ γ : Fin 4, ∑ δ : Fin 4,
            partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) b x * pre x δ a γ)) =
          ∑ b : Fin 4, sphereProjVec i x b *
            (∑ γ : Fin 4, ∑ δ : Fin 4,
              partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) b x *
                (∑ a : Fin 4, incomingNullGen x a * pre x δ a γ)) :=
        fin4_quad_sum_T2 (incomingNullGen x) (sphereProjVec i x)
          (fun b γ δ => partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) b x)
          (pre x)
      rw [hfac]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hdA_sym : ∀ γ δ : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone (fun y => dA y δ γ) b x =
            partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) b x := by
        intro γ δ
        refine partialDerivWithin_cone_congr (fun y hy => ?_) hx_cone b
        dsimp only [dA]
        rw [(metric_inv_isSymm_of_vacuum hg hy).apply δ γ, minkowskiMetric_isSymm.apply δ γ]
      simp only [show ∀ δ γ, (∑ a : Fin 4, incomingNullGen x a * pre x δ a γ) =
        (1 / 2 : ℝ) * (dvCovec x γ * B x δ - dvCovec x δ * B x γ) from hLm_pre]
      have hz0 : (∑ γ : Fin 4, ∑ δ : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) b x *
            ((1 / 2 : ℝ) * (dvCovec x γ * B x δ - dvCovec x δ * B x γ))) = 0 := by
        simp only [Fin.sum_univ_four]
        rw [hdA_sym 1 0, hdA_sym 2 0, hdA_sym 2 1, hdA_sym 3 0, hdA_sym 3 1, hdA_sym 3 2]
        ring
      rw [hz0, mul_zero]
    have hT3 : (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
        (∑ γ : Fin 4, ∑ δ : Fin 4,
          dA x γ δ *
            (partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
              partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x))) = 0 :=
      ricci_incoming_proj_T3_eq_zero hK_pert hB_tan hx_in hx_cone i hA_x hK_sym_pd
        hEuler2_x hLm_rad0 hLL_ddK_x hLm_dK_x hPi_dv
    have hchr_x : ∀ γ μ ν : Fin 4,
        christoffelWithin SelfSimilarDoubleCone g x γ μ ν =
          ∑ δ : Fin 4, (g x)⁻¹ γ δ * pre x δ μ ν := by
      intro γ μ ν
      have hg_pd : ∀ p q σ : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone (fun z => g z p q) σ x =
            partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z p q) σ x := by
        intro p q σ
        have hr : (fun z => g z p q) = fun z => minkowskiMetric p q + K_g z p q := by
          funext z; dsimp only [K_g]; simp
        rw [hr, partialDerivWithin_cone_add_fn contDiffOn_const
          ((hK_pert.cn p q).of_le (by norm_num)) σ x hx_cone,
          partialDerivWithin_const, zero_add]
      unfold christoffelWithin
      dsimp only [pre]
      unfold preChristoffelWithin
      simp only [hg_pd, Fin.sum_univ_four]
      ring
    have hT4a : (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
        (∑ γ : Fin 4, ∑ ρ : Fin 4,
          christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
            christoffelWithin SelfSimilarDoubleCone g x ρ a b)) = 0 := by
      have hfac : (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
          (∑ γ : Fin 4, ∑ ρ : Fin 4,
            christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
              christoffelWithin SelfSimilarDoubleCone g x ρ a b)) =
          ∑ γ : Fin 4, ∑ ρ : Fin 4,
            christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
              (∑ δ : Fin 4, (g x)⁻¹ ρ δ *
                (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b * pre x δ a b)) := by
        have h1 : ∀ a b γ ρ : Fin 4,
            christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
              christoffelWithin SelfSimilarDoubleCone g x ρ a b =
            christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
              ∑ δ : Fin 4, (g x)⁻¹ ρ δ * pre x δ a b :=
          fun a b γ ρ => by rw [hchr_x ρ a b]
        simp_rw [h1]
        exact fin4_quint_sum_T4a (incomingNullGen x) (sphereProjVec i x)
          (fun γ ρ => christoffelWithin SelfSimilarDoubleCone g x γ γ ρ)
          (fun ρ δ => (g x)⁻¹ ρ δ) (pre x)
      rw [hfac]
      simp only [show ∀ δ, (∑ a : Fin 4, ∑ b : Fin 4,
        incomingNullGen x a * sphereProjVec i x b * pre x δ a b) =
        -(1 / 2 : ℝ) * B x i.succ * dvCovec x δ from hLm_Pi_pre]
      have hstep : (∑ γ : Fin 4, ∑ ρ : Fin 4,
          christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
            (∑ δ : Fin 4, (g x)⁻¹ ρ δ * (-(1 / 2 : ℝ) * B x i.succ * dvCovec x δ))) =
          (-(1 / 2 : ℝ) * B x i.succ) *
            (∑ γ : Fin 4, ∑ ρ : Fin 4,
              christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
                (∑ δ : Fin 4, (g x)⁻¹ ρ δ * dvCovec x δ)) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hstep]
      simp only [hAdv_x, hchr_x]
      have hstep2 : (∑ γ : Fin 4, ∑ ρ : Fin 4,
          (∑ δ : Fin 4, (g x)⁻¹ γ δ * pre x δ γ ρ) * (-(1 / 2 : ℝ) * incomingNullGen x ρ)) =
          -(1 / 2 : ℝ) * ∑ γ : Fin 4, ∑ δ : Fin 4, (g x)⁻¹ γ δ *
            (∑ ρ : Fin 4, incomingNullGen x ρ * pre x δ ρ γ) := by
        have hpre_sym : ∀ δ γ ρ : Fin 4, pre x δ γ ρ = pre x δ ρ γ := by
          intro δ γ ρ; dsimp only [pre]; unfold preChristoffelWithin
          rw [hK_sym_pd γ ρ δ x hx_cone]; ring
        simp only [hpre_sym, Fin.sum_univ_four]; ring
      rw [hstep2]
      simp only [show ∀ δ γ, (∑ ρ : Fin 4, incomingNullGen x ρ * pre x δ ρ γ) =
        (1 / 2 : ℝ) * (dvCovec x γ * B x δ - dvCovec x δ * B x γ) from hLm_pre]
      have hA_sym : ∀ γ δ : Fin 4, (g x)⁻¹ δ γ = (g x)⁻¹ γ δ :=
        fun γ δ => (metric_inv_isSymm_of_vacuum hg hx_cone).apply γ δ
      have hz0 : (∑ γ : Fin 4, ∑ δ : Fin 4, (g x)⁻¹ γ δ *
          ((1 / 2 : ℝ) * (dvCovec x γ * B x δ - dvCovec x δ * B x γ))) = 0 := by
        simp only [Fin.sum_univ_four]
        rw [hA_sym 0 1, hA_sym 0 2, hA_sym 1 2, hA_sym 0 3, hA_sym 1 3, hA_sym 2 3]
        ring
      rw [hz0]; ring
    have hT4b : (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
        (∑ γ : Fin 4, ∑ ρ : Fin 4,
          christoffelWithin SelfSimilarDoubleCone g x γ b ρ *
            christoffelWithin SelfSimilarDoubleCone g x ρ a γ)) = 0 := by
      have hV : ∀ ρ γ : Fin 4,
          (∑ a : Fin 4, incomingNullGen x a *
            christoffelWithin SelfSimilarDoubleCone g x ρ a γ) =
          (1 / 2 : ℝ) * dvCovec x γ *
            (B x ρ - (1 / 2 : ℝ) * (B x 1 ^ 2 + B x 2 ^ 2 + B x 3 ^ 2) * incomingNullGen x ρ) +
          (1 / 4 : ℝ) * incomingNullGen x ρ * B x γ := by
        intro ρ γ
        simp only [hchr_x ρ _ γ]
        have hf : (∑ a : Fin 4, incomingNullGen x a * (∑ σ : Fin 4, (g x)⁻¹ ρ σ * pre x σ a γ)) =
            ∑ σ : Fin 4, (g x)⁻¹ ρ σ * (∑ a : Fin 4, incomingNullGen x a * pre x σ a γ) := by
          simp only [Fin.sum_univ_four]; ring
        rw [hf]
        simp only [show ∀ σ, (∑ a : Fin 4, incomingNullGen x a * pre x σ a γ) =
          (1 / 2 : ℝ) * (dvCovec x γ * B x σ - dvCovec x σ * B x γ) from fun σ => hLm_pre σ γ]
        calc (∑ σ : Fin 4, (g x)⁻¹ ρ σ *
                ((1 / 2 : ℝ) * (dvCovec x γ * B x σ - dvCovec x σ * B x γ)))
            = (1 / 2 : ℝ) * dvCovec x γ * (∑ σ : Fin 4, (g x)⁻¹ ρ σ * B x σ) -
              (1 / 2 : ℝ) * B x γ * (∑ σ : Fin 4, (g x)⁻¹ ρ σ * dvCovec x σ) := by
              simp only [Fin.sum_univ_four]; ring
          _ = _ := by rw [hAB_x ρ, hAdv_x ρ]; ring
      have hA_sym : ∀ γ δ : Fin 4, (g x)⁻¹ γ δ = (g x)⁻¹ δ γ :=
        fun γ δ => (metric_inv_isSymm_of_vacuum hg hx_cone).apply δ γ
      have hinner : ∀ b : Fin 4,
          (∑ γ : Fin 4, ∑ ρ : Fin 4,
            christoffelWithin SelfSimilarDoubleCone g x γ b ρ *
              (∑ a : Fin 4, incomingNullGen x a *
                christoffelWithin SelfSimilarDoubleCone g x ρ a γ)) =
          (1 / 4 : ℝ) * ∑ δ : Fin 4, B x δ *
            (∑ ρ : Fin 4, incomingNullGen x ρ * (pre x δ b ρ - pre x ρ b δ)) := by
        intro b
        simp only [hV, hchr_x _ b _]
        let S : ℝ := B x 1 ^ 2 + B x 2 ^ 2 + B x 3 ^ 2
        have h1 : (∑ γ : Fin 4, ∑ ρ : Fin 4,
            (∑ δ : Fin 4, (g x)⁻¹ γ δ * pre x δ b ρ) *
            ((1 / 2 : ℝ) * dvCovec x γ * (B x ρ - (1 / 2 : ℝ) * S * incomingNullGen x ρ) +
              (1 / 4 : ℝ) * incomingNullGen x ρ * B x γ)) =
            ∑ δ : Fin 4, ∑ ρ : Fin 4, pre x δ b ρ *
              ((1 / 2 : ℝ) * (B x ρ - (1 / 2 : ℝ) * S * incomingNullGen x ρ) *
                (∑ γ : Fin 4, (g x)⁻¹ δ γ * dvCovec x γ) +
               (1 / 4 : ℝ) * incomingNullGen x ρ *
                (∑ γ : Fin 4, (g x)⁻¹ δ γ * B x γ)) :=
          fin4_triple_sum_T4b (fun γ δ => (g x)⁻¹ γ δ) hA_sym
            (fun δ ρ => pre x δ b ρ) (dvCovec x)
            (fun ρ => B x ρ - (1 / 2 : ℝ) * S * incomingNullGen x ρ)
            (incomingNullGen x) (B x)
        change (∑ γ : Fin 4, ∑ ρ : Fin 4,
            (∑ δ : Fin 4, (g x)⁻¹ γ δ * pre x δ b ρ) *
            ((1 / 2 : ℝ) * dvCovec x γ * (B x ρ - (1 / 2 : ℝ) * S * incomingNullGen x ρ) +
              (1 / 4 : ℝ) * incomingNullGen x ρ * B x γ)) = _
        rw [h1]
        simp only [hAdv_x, hAB_x]
        change (∑ δ : Fin 4, ∑ ρ : Fin 4, pre x δ b ρ *
            ((1 / 2 : ℝ) * (B x ρ - (1 / 2 : ℝ) * S * incomingNullGen x ρ) *
              (-(1 / 2 : ℝ) * incomingNullGen x δ) +
             (1 / 4 : ℝ) * incomingNullGen x ρ *
              (B x δ - (1 / 2 : ℝ) * S * incomingNullGen x δ))) = _
        simp only [Fin.sum_univ_four]; ring
      have hpre_antisym : ∀ δ b ρ : Fin 4,
          pre x δ b ρ - pre x ρ b δ =
            partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ b) ρ x -
              partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z b ρ) δ x := by
        intro δ b ρ
        dsimp only [pre]; unfold preChristoffelWithin
        rw [hK_sym_pd δ ρ b x hx_cone, hK_sym_pd ρ b δ x hx_cone, hK_sym_pd b δ ρ x hx_cone]
        ring
      have hfac : (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
          (∑ γ : Fin 4, ∑ ρ : Fin 4,
            christoffelWithin SelfSimilarDoubleCone g x γ b ρ *
              christoffelWithin SelfSimilarDoubleCone g x ρ a γ)) =
          ∑ b : Fin 4, sphereProjVec i x b *
            (∑ γ : Fin 4, ∑ ρ : Fin 4,
              christoffelWithin SelfSimilarDoubleCone g x γ b ρ *
                (∑ a : Fin 4, incomingNullGen x a *
                  christoffelWithin SelfSimilarDoubleCone g x ρ a γ)) :=
        fin4_quad_sum_T2 (incomingNullGen x) (sphereProjVec i x)
          (fun b γ ρ => christoffelWithin SelfSimilarDoubleCone g x γ b ρ)
          (fun ρ a γ => christoffelWithin SelfSimilarDoubleCone g x ρ a γ)
      rw [hfac]
      simp only [hinner, hpre_antisym]
      have hsub_rho : ∀ b δ : Fin 4,
          (∑ ρ : Fin 4, incomingNullGen x ρ *
            (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ b) ρ x -
              partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z b ρ) δ x)) =
          dvCovec x b * B x δ + 8 * dvCovec x b * dvCovec x δ * dtWithin (dnAlpha K_g) x := by
        intro b δ
        have hs : (∑ ρ : Fin 4, incomingNullGen x ρ *
            (partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ b) ρ x -
              partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z b ρ) δ x)) =
            (∑ ρ : Fin 4, incomingNullGen x ρ *
              partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z δ b) ρ x) -
            (∑ ρ : Fin 4, incomingNullGen x ρ *
              partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z b ρ) δ x) := by
          simp only [Fin.sum_univ_four]; ring
        rw [hs, hLm_rad0 δ b, hLm_dK_x b δ]; ring
      simp only [hsub_rho]
      calc (∑ b : Fin 4, sphereProjVec i x b *
              ((1 / 4 : ℝ) * ∑ δ : Fin 4, B x δ *
                (dvCovec x b * B x δ + 8 * dvCovec x b * dvCovec x δ * dtWithin (dnAlpha K_g) x)))
          = (1 / 4 : ℝ) * (∑ δ : Fin 4, B x δ *
              (B x δ + 8 * dvCovec x δ * dtWithin (dnAlpha K_g) x)) *
              (∑ b : Fin 4, sphereProjVec i x b * dvCovec x b) := by
            simp only [Fin.sum_univ_four]; ring
        _ = 0 := by rw [hPi_dv, mul_zero]
    have hdiff_zero :
        bilinearEval (ricciTensorWithin SelfSimilarDoubleCone g x)
          (incomingNullGen x) (sphereProjVec i x) -
        bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone K_g x)
          (incomingNullGen x) (sphereProjVec i x) = 0 := by
      have hsum_ab :
          bilinearEval (ricciTensorWithin SelfSimilarDoubleCone g x)
            (incomingNullGen x) (sphereProjVec i x) -
          bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone K_g x)
            (incomingNullGen x) (sphereProjVec i x) =
          ∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
            (ricciTensorWithin SelfSimilarDoubleCone g x a b -
              linearizedRicciWithin SelfSimilarDoubleCone K_g x a b) := by
        unfold bilinearEval; simp only [Fin.sum_univ_four]; ring
      rw [hsum_ab]
      have hdecomp_x : ∀ a b : Fin 4,
          ricciTensorWithin SelfSimilarDoubleCone g x a b -
            linearizedRicciWithin SelfSimilarDoubleCone K_g x a b =
          (∑ γ : Fin 4, ∑ δ : Fin 4,
              partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x * pre x δ a b) -
           (∑ γ : Fin 4, ∑ δ : Fin 4,
              partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) b x * pre x δ a γ) +
           (∑ γ : Fin 4, ∑ δ : Fin 4,
              dA x γ δ *
                (partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
                  partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x)) +
           (∑ γ : Fin 4, ∑ ρ : Fin 4,
              christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
                christoffelWithin SelfSimilarDoubleCone g x ρ a b) -
           (∑ γ : Fin 4, ∑ ρ : Fin 4,
              christoffelWithin SelfSimilarDoubleCone g x γ b ρ *
                christoffelWithin SelfSimilarDoubleCone g x ρ a γ) :=
        fun a b => ricci_sub_linearizedRicci_decomp hgC2 hg hx_cone a b
      simp only [hdecomp_x]
      have hlin5 : (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
          ((∑ γ : Fin 4, ∑ δ : Fin 4,
              partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x * pre x δ a b) -
           (∑ γ : Fin 4, ∑ δ : Fin 4,
              partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) b x * pre x δ a γ) +
           (∑ γ : Fin 4, ∑ δ : Fin 4,
              dA x γ δ *
                (partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
                  partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x)) +
           (∑ γ : Fin 4, ∑ ρ : Fin 4,
              christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
                christoffelWithin SelfSimilarDoubleCone g x ρ a b) -
           (∑ γ : Fin 4, ∑ ρ : Fin 4,
              christoffelWithin SelfSimilarDoubleCone g x γ b ρ *
                christoffelWithin SelfSimilarDoubleCone g x ρ a γ))) =
          (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
            (∑ γ : Fin 4, ∑ δ : Fin 4,
              partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x * pre x δ a b)) -
          (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
            (∑ γ : Fin 4, ∑ δ : Fin 4,
              partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) b x * pre x δ a γ)) +
          (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
            (∑ γ : Fin 4, ∑ δ : Fin 4,
              dA x γ δ *
                (partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
                  partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x))) +
          (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
            (∑ γ : Fin 4, ∑ ρ : Fin 4,
              christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
                christoffelWithin SelfSimilarDoubleCone g x ρ a b)) -
          (∑ a : Fin 4, ∑ b : Fin 4, incomingNullGen x a * sphereProjVec i x b *
            (∑ γ : Fin 4, ∑ ρ : Fin 4,
              christoffelWithin SelfSimilarDoubleCone g x γ b ρ *
                christoffelWithin SelfSimilarDoubleCone g x ρ a γ)) :=
        fin4_double_sum_lin5 (incomingNullGen x) (sphereProjVec i x)
          (fun a b => ∑ γ : Fin 4, ∑ δ : Fin 4,
            partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) γ x * pre x δ a b)
          (fun a b => ∑ γ : Fin 4, ∑ δ : Fin 4,
            partialDerivWithin SelfSimilarDoubleCone (fun y => dA y γ δ) b x * pre x δ a γ)
          (fun a b => ∑ γ : Fin 4, ∑ δ : Fin 4,
            dA x γ δ *
              (partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a b) γ x -
                partialDerivWithin SelfSimilarDoubleCone (fun y => pre y δ a γ) b x))
          (fun a b => ∑ γ : Fin 4, ∑ ρ : Fin 4,
            christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
              christoffelWithin SelfSimilarDoubleCone g x ρ a b)
          (fun a b => ∑ γ : Fin 4, ∑ ρ : Fin 4,
            christoffelWithin SelfSimilarDoubleCone g x γ b ρ *
              christoffelWithin SelfSimilarDoubleCone g x ρ a γ)
      rw [hlin5, hT1, hT2, hT3, hT4a, hT4b]; ring
    have hric_g0 : bilinearEval (ricciTensorWithin SelfSimilarDoubleCone g x)
        (incomingNullGen x) (sphereProjVec i x) = 0 := by
      rw [(hg.1 x hx_cone).2.2]; simp [bilinearEval]
    have hdric0 : bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone K_g x)
        (incomingNullGen x) (sphereProjVec i x) = 0 := by
      linarith [hdiff_zero, hric_g0]
    have hid_in_proj := linearizedRicciWithin_in_proj_unit hK_pert i x hx_sl
    have hPA0 : sphereProjDerivWithin i (dnAlpha K_g) x = 0 :=
      (partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
        ((contDiffOn_dnAlpha hK_pert.cn).of_le (by norm_num)) hAlpha_in0 hx_in).2.1 i
    rw [hdric0, hx0, hPA0] at hid_in_proj
    linarith
  intro y hy
  obtain ⟨hx_in, hx_sl⟩ := inv_spatialRadius_smul_mem_incomingUnitSphere hy
  let x := (spatialRadius y)⁻¹ • y
  have hBx : ∀ μ : Fin 4, B x μ = 0 := by
    intro μ; fin_cases μ <;> simp [B, hUnit_zero x hx_in hx_sl]
  have hQx : dnQvv K_g x = 0 := by
    rw [(hA_in_eq x hx_in).1, hBx 1, hBx 2, hBx 3]; ring
  have hKx : ∀ μ ν : Fin 4, K_g x μ ν = 0 := by
    intro μ ν; rw [hK_in_form x hx_in μ ν, hQx, hBx μ, hBx ν]; ring
  ext μ ν
  have hr_pos : 0 < spatialRadius y := Real.sqrt_pos.mpr hy.1
  have hy_cone := incomingNullCone_subset_selfSimilarDoubleCone hy
  have hconst := eq_of_isZeroHomogOnCone_smul
    ((hK_pert.cn μ ν).of_le (by norm_num))
    (isZeroHomogOnCone_entry_of_perturbation hK_pert μ ν)
    hy_cone (inv_pos.mpr hr_pos)
  dsimp only [K_g] at hKx ⊢
  rw [← hconst]
  exact hKx μ ν

theorem remainder_eq_zero_on_incomingNullCone {g : Spacetime4 → MetricTensor4} (ε : ℝ)
    (hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g) (hIn : HasIncomingFGQuadrupoleData g ε) :
    ∀ y ∈ IncomingNullCone, g y - (minkowskiMetric + ε • fgVDNLinearWave y) = 0 := by
  intro y hy
  have hK0 := sub_minkowski_eq_zero_on_incomingNullCone ε hgC2 hg hIn y hy
  have hF0 := fgVDNLinearWave_eq_zero_on_incomingNullCone hy
  ext μ ν
  have hk := congrFun (congrFun hK0 μ) ν
  have hf := congrFun (congrFun hF0 μ) ν
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul] at hk hf ⊢
  linear_combination hk - ε * hf

theorem linearizedRicciWithin_remainder_eq_dvCovec_mul_on_incomingNullCone
    {g : Spacetime4 → MetricTensor4} (ε : ℝ)
    (hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g) (hIn : HasIncomingFGQuadrupoleData g ε)
    {x : Spacetime4} (hx_in : x ∈ IncomingNullCone) :
    ∃ c_x : ℝ, ∀ a b : Fin 4,
      linearizedRicciWithin SelfSimilarDoubleCone
        (fun z => g z - (minkowskiMetric + ε • fgVDNLinearWave z)) x a b =
        c_x * dvCovec x a * dvCovec x b := by
  let K_g : Spacetime4 → MetricTensor4 := fun z => g z - minkowskiMetric
  let R : Spacetime4 → MetricTensor4 := fun z => g z - (minkowskiMetric + ε • fgVDNLinearWave z)
  have hK_pert := isVShiftDoubleNullLinearPerturbation_sub_minkowski (by norm_num : 1 ≤ 2) hgC2 hg
  have hR_pert := isVShiftDoubleNullLinearPerturbation_remainder (by norm_num : 1 ≤ 2) ε hgC2 hg
  have hK_in0 : ∀ z ∈ IncomingNullCone, K_g z = 0 :=
    sub_minkowski_eq_zero_on_incomingNullCone ε hgC2 hg hIn
  have hx_cone := incomingNullCone_subset_selfSimilarDoubleCone hx_in
  let M : MetricTensor4 := Matrix.of fun μ ν => 2 * dtWithin (fun z => K_g z μ ν) x
  have hK_entry0 : ∀ μ ν : Fin 4, ∀ z ∈ IncomingNullCone, K_g z μ ν = 0 := by
    intro μ ν z hz; rw [hK_in0 z hz]; rfl
  have hpd_K_x : ∀ μ ν σ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) σ x =
        dvCovec x σ * M μ ν := by
    intro μ ν σ
    rw [(partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
      ((hK_pert.cn μ ν).of_le (by norm_num)) (hK_entry0 μ ν) hx_in).2.2.2 σ]
    dsimp only [M]; simp only [Matrix.of_apply]; ring
  have hM_symm : M.IsSymm := by
    ext μ ν
    dsimp only [M]; simp only [Matrix.transpose_apply, Matrix.of_apply]
    unfold dtWithin
    rw [partialDerivWithin_cone_congr
      (fun z hz => (hK_pert.symm z hz).apply ν μ) hx_cone 0]
  have hM_LL : bilinearEval M (incomingNullGen x) (incomingNullGen x) = 0 := by
    have h1 : partialDerivWithin SelfSimilarDoubleCone
        (fun z => bilinearEval (K_g z) (incomingNullGen z) (incomingNullGen z)) 0 x =
        bilinearEval
          (Matrix.of fun μ ν =>
            partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) 0 x)
          (incomingNullGen x) (incomingNullGen x) := by
      unfold bilinearEval
      have hL1 := contDiffOn_incomingNullGen 1
      have hK1 : ∀ μ ν, ContDiffOn ℝ 1 (fun z => K_g z μ ν) SelfSimilarDoubleCone :=
        fun μ ν => (hK_pert.cn μ ν).of_le (by norm_num)
      rw [partialDerivWithin_cone_fin4_sum_fn
        (fun μ => ContDiffOn.sum fun ν _ => ((hL1 μ).mul (hK1 μ ν)).mul (hL1 ν)) 0 x hx_cone]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [partialDerivWithin_cone_fin4_sum_fn
        (fun ν => ((hL1 μ).mul (hK1 μ ν)).mul (hL1 ν)) 0 x hx_cone]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [partialDerivWithin_cone_mul_fn ((hL1 μ).mul (hK1 μ ν)) (hL1 ν) 0 x hx_cone,
        partialDerivWithin_cone_mul_fn (hL1 μ) (hK1 μ ν) 0 x hx_cone,
        hK_entry0 μ ν x hx_in]
      simp only [Matrix.of_apply]; ring
    have h0 : partialDerivWithin SelfSimilarDoubleCone
        (fun z => bilinearEval (K_g z) (incomingNullGen z) (incomingNullGen z)) 0 x = 0 := by
      rw [partialDerivWithin_cone_congr hK_pert.null_in hx_cone 0, partialDerivWithin_const]
    rw [h1] at h0
    unfold bilinearEval at h0 ⊢
    dsimp only [M, dtWithin]
    simp only [Matrix.of_apply, Fin.sum_univ_four] at h0 ⊢
    linarith
  have hM_LP : ∀ m : Fin 3, bilinearEval M (incomingNullGen x) (sphereProjVec m x) = 0 := by
    intro m
    have h1 : partialDerivWithin SelfSimilarDoubleCone
        (fun z => bilinearEval (K_g z) (incomingNullGen z) (sphereProjVec m z)) 0 x =
        bilinearEval
          (Matrix.of fun μ ν =>
            partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z μ ν) 0 x)
          (incomingNullGen x) (sphereProjVec m x) := by
      unfold bilinearEval
      have hL1 := contDiffOn_incomingNullGen 1
      have hP1 := contDiffOn_sphereProjVec 1 m
      have hK1 : ∀ μ ν, ContDiffOn ℝ 1 (fun z => K_g z μ ν) SelfSimilarDoubleCone :=
        fun μ ν => (hK_pert.cn μ ν).of_le (by norm_num)
      rw [partialDerivWithin_cone_fin4_sum_fn
        (fun μ => ContDiffOn.sum fun ν _ => ((hL1 μ).mul (hK1 μ ν)).mul (hP1 ν)) 0 x hx_cone]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [partialDerivWithin_cone_fin4_sum_fn
        (fun ν => ((hL1 μ).mul (hK1 μ ν)).mul (hP1 ν)) 0 x hx_cone]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [partialDerivWithin_cone_mul_fn ((hL1 μ).mul (hK1 μ ν)) (hP1 ν) 0 x hx_cone,
        partialDerivWithin_cone_mul_fn (hL1 μ) (hK1 μ ν) 0 x hx_cone,
        hK_entry0 μ ν x hx_in]
      simp only [Matrix.of_apply]; ring
    have h0 : partialDerivWithin SelfSimilarDoubleCone
        (fun z => bilinearEval (K_g z) (incomingNullGen z) (sphereProjVec m z)) 0 x = 0 := by
      rw [partialDerivWithin_cone_congr (fun z hz => hK_pert.orth_in z hz m) hx_cone 0,
        partialDerivWithin_const]
    rw [h1] at h0
    unfold bilinearEval at h0 ⊢
    dsimp only [M, dtWithin]
    simp only [Matrix.of_apply, Fin.sum_univ_four] at h0 ⊢
    linarith
  let m_a : ℝ := bilinearEval M (incomingNullGen x) (outgoingNullGen x)
  have hM_Lm : ∀ μ : Fin 4,
      (∑ ν : Fin 4, M μ ν * incomingNullGen x ν) = m_a * dvCovec x μ := by
    intro μ
    have hbil : (∑ ν : Fin 4, M μ ν * incomingNullGen x ν) =
        bilinearEval M (Pi.single μ (1 : ℝ)) (incomingNullGen x) := by
      simp [bilinearEval, Pi.single_apply]
    rw [hbil]
    have hdec := spacetime4_eq_null_sphereProj_decomp hx_in.1 (Pi.single μ (1 : ℝ))
    conv_lhs => arg 2; rw [hdec]
    have hPL : ∀ m : Fin 3, bilinearEval M (sphereProjVec m x) (incomingNullGen x) = 0 :=
      fun m => (bilinearEval_symm hM_symm _ _).trans (hM_LP m)
    have hLpLm : bilinearEval M (outgoingNullGen x) (incomingNullGen x) = m_a :=
      bilinearEval_symm hM_symm _ _
    have hdv_s : dotProduct (dvCovec x) (Pi.single μ (1 : ℝ)) = dvCovec x μ := by
      simp [dotProduct, Pi.single_apply]
    simp only [bilinearEval_add_left, bilinearEval_smul_left, bilinearEval_fin3_sum_left,
      hM_LL, hPL, hLpLm, hdv_s, mul_zero, zero_add, add_zero, Finset.sum_const_zero]
    ring
  have hgx_eq : g x = minkowskiMetric := by
    ext μ ν; have h := hK_entry0 μ ν x hx_in; dsimp only [K_g] at h; simp at h; linarith
  have hgx_inv : (g x)⁻¹ = minkowskiMetric := by
    rw [hgx_eq, minkowskiMetric_inv]
  have hdA_x0 : ∀ γ δ : Fin 4, (g x)⁻¹ γ δ - minkowskiMetric γ δ = 0 := by
    intro γ δ; rw [hgx_inv, sub_self]
  have hpd_dA_x : ∀ γ δ u : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone
        (fun y => (g y)⁻¹ γ δ - minkowskiMetric γ δ) u x =
      -dvCovec x u * (minkowskiMetric * M * minkowskiMetric) γ δ := by
    intro γ δ u
    rw [partialDerivWithin_cone_sub_fn
      ((contDiffOn_metric_inv_of_vacuum hgC2 hg γ δ).of_le (by norm_num))
      contDiffOn_const u x hx_cone,
      partialDerivWithin_const, sub_zero,
      partialDerivWithin_metric_inv_of_vacuum
        (fun μ ν => (hgC2 μ ν).of_le (by norm_num)) hg hx_cone γ δ u,
      hgx_inv]
    simp only [show ∀ μ ν, (fun y => g y μ ν - minkowskiMetric μ ν) = fun y => K_g y μ ν from
      fun _ _ => rfl, hpd_K_x, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  have hpre_x : ∀ δ a b : Fin 4,
      preChristoffelWithin SelfSimilarDoubleCone K_g x δ a b =
      (1 / 2 : ℝ) * (dvCovec x a * M δ b + dvCovec x b * M δ a - dvCovec x δ * M a b) := by
    intro δ a b; unfold preChristoffelWithin; simp only [hpd_K_x]
  have heta_dv_x : ∀ μ : Fin 4,
      (∑ κ : Fin 4, minkowskiMetric μ κ * dvCovec x κ) = -(1 / 2 : ℝ) * incomingNullGen x μ := by
    intro μ
    have hm0 : minkowskiMetric 0 0 = -1 := rfl
    have hm1 : minkowskiMetric 1 1 = 1 := rfl
    have hm2 : minkowskiMetric 2 2 = 1 := rfl
    have hm3 : minkowskiMetric 3 3 = 1 := rfl
    have hmoff : ∀ p q : Fin 4, p ≠ q → minkowskiMetric p q = 0 :=
      fun _ _ hne => Matrix.diagonal_apply_ne _ hne
    fin_cases μ <;>
      (simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three, Fin.sum_univ_four,
         dvCovec, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
         incomingNullGen_zero, incomingNullGen_one, incomingNullGen_two, incomingNullGen_three]
       try rw [hm0]
       try rw [hm1]
       try rw [hm2]
       try rw [hm3]
       try rw [hmoff 0 1 (by decide), hmoff 0 2 (by decide), hmoff 0 3 (by decide)]
       try rw [hmoff 1 0 (by decide), hmoff 1 2 (by decide), hmoff 1 3 (by decide)]
       try rw [hmoff 2 0 (by decide), hmoff 2 1 (by decide), hmoff 2 3 (by decide)]
       try rw [hmoff 3 0 (by decide), hmoff 3 1 (by decide), hmoff 3 2 (by decide)]
       ring)
  let N : MetricTensor4 := minkowskiMetric * M
  have hN_Lm : ∀ γ : Fin 4,
      (∑ ρ : Fin 4, N γ ρ * incomingNullGen x ρ) = -(m_a / 2) * incomingNullGen x γ := by
    intro γ
    have hf : (∑ ρ : Fin 4, N γ ρ * incomingNullGen x ρ) =
        ∑ μ : Fin 4, minkowskiMetric γ μ * (∑ ρ : Fin 4, M μ ρ * incomingNullGen x ρ) := by
      dsimp only [N]; simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [hf]; simp only [hM_Lm]
    calc (∑ μ : Fin 4, minkowskiMetric γ μ * (m_a * dvCovec x μ))
        = m_a * (∑ μ : Fin 4, minkowskiMetric γ μ * dvCovec x μ) := by
          simp only [Fin.sum_univ_four]; ring
      _ = -(m_a / 2) * incomingNullGen x γ := by rw [heta_dv_x γ]; ring
  have hdv_N : ∀ ρ : Fin 4,
      (∑ γ : Fin 4, dvCovec x γ * N γ ρ) = -(m_a / 2) * dvCovec x ρ := by
    intro ρ
    have hM_sym_val : ∀ μ : Fin 4, M μ ρ = M ρ μ := fun μ => hM_symm.apply ρ μ
    have heta_sym_val : ∀ γ μ : Fin 4, minkowskiMetric γ μ = minkowskiMetric μ γ :=
      fun γ μ => minkowskiMetric_isSymm.apply μ γ
    have hf : (∑ γ : Fin 4, dvCovec x γ * N γ ρ) =
        ∑ μ : Fin 4, M ρ μ * (∑ γ : Fin 4, minkowskiMetric μ γ * dvCovec x γ) := by
      dsimp only [N]
      simp only [Matrix.mul_apply, hM_sym_val, heta_sym_val, Fin.sum_univ_four]
      ring
    rw [hf]; simp only [heta_dv_x]
    calc (∑ μ : Fin 4, M ρ μ * (-(1 / 2 : ℝ) * incomingNullGen x μ))
        = -(1 / 2 : ℝ) * (∑ μ : Fin 4, M ρ μ * incomingNullGen x μ) := by
          simp only [Fin.sum_univ_four]; ring
      _ = -(m_a / 2) * dvCovec x ρ := by rw [hM_Lm ρ]; ring
  have hchr_N : ∀ γ a b : Fin 4,
      christoffelWithin SelfSimilarDoubleCone g x γ a b =
      (1 / 2 : ℝ) * (dvCovec x a * N γ b + dvCovec x b * N γ a +
        (1 / 2 : ℝ) * incomingNullGen x γ * M a b) := by
    intro γ a b
    have hg_pd : ∀ p q σ : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone (fun z => g z p q) σ x =
          partialDerivWithin SelfSimilarDoubleCone (fun z => K_g z p q) σ x := by
      intro p q σ
      have hr : (fun z => g z p q) = fun z => minkowskiMetric p q + K_g z p q := by
        funext z; dsimp only [K_g]; simp
      rw [hr, partialDerivWithin_cone_add_fn contDiffOn_const
        ((hK_pert.cn p q).of_le (by norm_num)) σ x hx_cone,
        partialDerivWithin_const, zero_add]
    unfold christoffelWithin
    rw [hgx_inv]
    simp only [hg_pd, hpd_K_x]
    have hf : (1 / 2 : ℝ) * (∑ δ : Fin 4, minkowskiMetric γ δ *
        (dvCovec x a * M δ b + dvCovec x b * M δ a - dvCovec x δ * M a b)) =
        (1 / 2 : ℝ) * (dvCovec x a * N γ b + dvCovec x b * N γ a -
          M a b * (∑ δ : Fin 4, minkowskiMetric γ δ * dvCovec x δ)) := by
      dsimp only [N]; simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [hf, heta_dv_x γ]; ring
  have hdv_Lm_x : ∑ κ : Fin 4, dvCovec x κ * incomingNullGen x κ = 0 :=
    dvCovec_dot_incomingNullGen hx_in.1
  let trN : ℝ := ∑ γ : Fin 4, N γ γ
  let trN2 : ℝ := ∑ γ : Fin 4, ∑ ρ : Fin 4, N γ ρ * N ρ γ
  let c_x : ℝ := -(-(1 / 4 : ℝ) * m_a ^ 2 + (1 / 2 : ℝ) * trN2 -
    (1 / 4 : ℝ) * m_a * trN - (1 / 4 : ℝ) * (trN2 + (1 / 2 : ℝ) * m_a ^ 2))
  refine ⟨c_x, fun a b => ?_⟩
  have hKR : K_g = fun z => R z + ε • fgVDNLinearWave z := by
    funext z; ext p q; dsimp only [K_g, R]
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hdric_R : linearizedRicciWithin SelfSimilarDoubleCone R x a b =
      -(ricciTensorWithin SelfSimilarDoubleCone g x a b -
        linearizedRicciWithin SelfSimilarDoubleCone K_g x a b) := by
    have hF2 : ∀ p q : Fin 4,
        ContDiffOn ℝ 2 (fun z => (ε • fgVDNLinearWave z) p q) SelfSimilarDoubleCone :=
      fun p q => contDiffOn_const.mul ((isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 2).cn p q)
    have hdK : linearizedRicciWithin SelfSimilarDoubleCone K_g x a b =
        linearizedRicciWithin SelfSimilarDoubleCone R x a b := by
      conv_lhs => rw [hKR]
      rw [linearizedRicciWithin_cone_add hR_pert.cn hF2 x hx_cone a b,
        linearizedRicciWithin_cone_smul ε
          (isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 2).cn x hx_cone a b,
        linearizedRicciWithin_fgVDNLinearWave_eq_zero hx_cone,
        Matrix.zero_apply, mul_zero, add_zero]
    have hr0 : ricciTensorWithin SelfSimilarDoubleCone g x a b = 0 := by
      rw [(hg.1 x hx_cone).2.2]; rfl
    rw [← hdK, hr0, zero_sub, neg_neg]
  rw [hdric_R, ricci_sub_linearizedRicci_decomp hgC2 hg hx_cone a b]
  simp only [hdA_x0, zero_mul, Finset.sum_const_zero, add_zero]
  have hS1 : (∑ γ : Fin 4, ∑ δ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone
        (fun y => (g y)⁻¹ γ δ - minkowskiMetric γ δ) γ x *
      preChristoffelWithin SelfSimilarDoubleCone K_g x δ a b) =
      -(1 / 4 : ℝ) * m_a ^ 2 * dvCovec x a * dvCovec x b := by
    simp only [hpd_dA_x, hpre_x]
    have hf1 : (∑ γ : Fin 4, ∑ δ : Fin 4,
        (-dvCovec x γ * (minkowskiMetric * M * minkowskiMetric) γ δ) *
        ((1 / 2 : ℝ) * (dvCovec x a * M δ b + dvCovec x b * M δ a - dvCovec x δ * M a b))) =
        -(1 / 2 : ℝ) * ∑ δ : Fin 4,
          (∑ ρ : Fin 4, (∑ γ : Fin 4, dvCovec x γ * N γ ρ) * minkowskiMetric ρ δ) *
          (dvCovec x a * M δ b + dvCovec x b * M δ a - dvCovec x δ * M a b) := by
      dsimp only [N]; simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [hf1]; simp only [hdv_N]
    have hf2 : ∀ δ : Fin 4,
        (∑ ρ : Fin 4, (-(m_a / 2) * dvCovec x ρ) * minkowskiMetric ρ δ) =
        (m_a / 4) * incomingNullGen x δ := by
      intro δ
      have hs : (∑ ρ : Fin 4, (-(m_a / 2) * dvCovec x ρ) * minkowskiMetric ρ δ) =
          -(m_a / 2) * (∑ ρ : Fin 4, minkowskiMetric δ ρ * dvCovec x ρ) := by
        have he : ∀ ρ : Fin 4, minkowskiMetric ρ δ = minkowskiMetric δ ρ :=
          fun ρ => minkowskiMetric_isSymm.apply δ ρ
        simp only [he, Fin.sum_univ_four]; ring
      rw [hs, heta_dv_x δ]; ring
    simp only [hf2]
    have hMb : (∑ δ : Fin 4, incomingNullGen x δ * M δ b) = m_a * dvCovec x b := by
      calc (∑ δ : Fin 4, incomingNullGen x δ * M δ b)
          = ∑ δ : Fin 4, M b δ * incomingNullGen x δ :=
            Finset.sum_congr rfl fun δ _ => by rw [hM_symm.apply b δ]; ring
        _ = m_a * dvCovec x b := hM_Lm b
    have hMa : (∑ δ : Fin 4, incomingNullGen x δ * M δ a) = m_a * dvCovec x a := by
      calc (∑ δ : Fin 4, incomingNullGen x δ * M δ a)
          = ∑ δ : Fin 4, M a δ * incomingNullGen x δ :=
            Finset.sum_congr rfl fun δ _ => by rw [hM_symm.apply a δ]; ring
        _ = m_a * dvCovec x a := hM_Lm a
    have hf3 : -(1 / 2 : ℝ) * (∑ δ : Fin 4, ((m_a / 4) * incomingNullGen x δ) *
        (dvCovec x a * M δ b + dvCovec x b * M δ a - dvCovec x δ * M a b)) =
        -(m_a / 8) * (dvCovec x a * (∑ δ : Fin 4, incomingNullGen x δ * M δ b) +
          dvCovec x b * (∑ δ : Fin 4, incomingNullGen x δ * M δ a) -
          M a b * (∑ δ : Fin 4, dvCovec x δ * incomingNullGen x δ)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hf3, hMb, hMa, hdv_Lm_x]; ring
  have hS2 : (∑ γ : Fin 4, ∑ δ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone
        (fun y => (g y)⁻¹ γ δ - minkowskiMetric γ δ) b x *
      preChristoffelWithin SelfSimilarDoubleCone K_g x δ a γ) =
      -(1 / 2 : ℝ) * trN2 * dvCovec x a * dvCovec x b := by
    simp only [hpd_dA_x, hpre_x]
    have hsym_eMe : ∀ γ δ : Fin 4,
        (minkowskiMetric * M * minkowskiMetric) δ γ =
          (minkowskiMetric * M * minkowskiMetric) γ δ := by
      intro γ δ
      have heMe_symm : (minkowskiMetric * M * minkowskiMetric).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
          minkowskiMetric_isSymm.eq, hM_symm.eq, Matrix.mul_assoc]
      exact heMe_symm.apply γ δ
    have hanti0 : (∑ γ : Fin 4, ∑ δ : Fin 4,
        (minkowskiMetric * M * minkowskiMetric) γ δ *
        (dvCovec x γ * M δ a - dvCovec x δ * M a γ)) = 0 :=
      fin4_double_sum_symm_antisym hsym_eMe fun p q => by
        rw [hM_symm.apply p a, hM_symm.apply q a]; ring
    have htr_eq : (∑ γ : Fin 4, ∑ δ : Fin 4,
        (minkowskiMetric * M * minkowskiMetric) γ δ * M δ γ) = trN2 := by
      dsimp only [trN2, N]; simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    calc (∑ γ : Fin 4, ∑ δ : Fin 4,
            (-dvCovec x b * (minkowskiMetric * M * minkowskiMetric) γ δ) *
            ((1 / 2 : ℝ) * (dvCovec x a * M δ γ + dvCovec x γ * M δ a - dvCovec x δ * M a γ)))
        = -(1 / 2 : ℝ) * dvCovec x a * dvCovec x b *
            (∑ γ : Fin 4, ∑ δ : Fin 4, (minkowskiMetric * M * minkowskiMetric) γ δ * M δ γ) -
          (1 / 2 : ℝ) * dvCovec x b *
            (∑ γ : Fin 4, ∑ δ : Fin 4,
              (minkowskiMetric * M * minkowskiMetric) γ δ *
              (dvCovec x γ * M δ a - dvCovec x δ * M a γ)) := by
          simp only [Fin.sum_univ_four]; ring
      _ = -(1 / 2 : ℝ) * trN2 * dvCovec x a * dvCovec x b := by
          rw [htr_eq, hanti0]; ring
  have hS3 : (∑ γ : Fin 4, ∑ ρ : Fin 4,
      christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
        christoffelWithin SelfSimilarDoubleCone g x ρ a b) =
      -(1 / 4 : ℝ) * m_a * trN * dvCovec x a * dvCovec x b := by
    have htr_chr : ∀ ρ : Fin 4,
        (∑ γ : Fin 4, christoffelWithin SelfSimilarDoubleCone g x γ γ ρ) =
        (1 / 2 : ℝ) * dvCovec x ρ * trN := by
      intro ρ
      simp only [hchr_N]
      have h1 : (∑ γ : Fin 4, (1 / 2 : ℝ) *
          (dvCovec x γ * N γ ρ + dvCovec x ρ * N γ γ +
            (1 / 2 : ℝ) * incomingNullGen x γ * M γ ρ)) =
          (1 / 2 : ℝ) * (∑ γ : Fin 4, dvCovec x γ * N γ ρ) +
          (1 / 2 : ℝ) * dvCovec x ρ * trN +
          (1 / 4 : ℝ) * (∑ γ : Fin 4, M ρ γ * incomingNullGen x γ) := by
        dsimp only [trN]
        have hm : ∀ γ : Fin 4, M γ ρ = M ρ γ := fun γ => hM_symm.apply ρ γ
        simp only [hm, Fin.sum_univ_four]; ring
      rw [h1, hdv_N ρ, hM_Lm ρ]; ring
    have hfac : (∑ γ : Fin 4, ∑ ρ : Fin 4,
        christoffelWithin SelfSimilarDoubleCone g x γ γ ρ *
          christoffelWithin SelfSimilarDoubleCone g x ρ a b) =
        ∑ ρ : Fin 4, (∑ γ : Fin 4, christoffelWithin SelfSimilarDoubleCone g x γ γ ρ) *
          christoffelWithin SelfSimilarDoubleCone g x ρ a b := by
      simp only [Fin.sum_univ_four]; ring
    rw [hfac]; simp only [htr_chr]; simp only [hchr_N]
    have hf2 : (∑ ρ : Fin 4, ((1 / 2 : ℝ) * dvCovec x ρ * trN) *
        ((1 / 2 : ℝ) * (dvCovec x a * N ρ b + dvCovec x b * N ρ a +
          (1 / 2 : ℝ) * incomingNullGen x ρ * M a b))) =
        (1 / 4 : ℝ) * trN * (dvCovec x a * (∑ ρ : Fin 4, dvCovec x ρ * N ρ b) +
          dvCovec x b * (∑ ρ : Fin 4, dvCovec x ρ * N ρ a) +
          (1 / 2 : ℝ) * M a b * (∑ ρ : Fin 4, dvCovec x ρ * incomingNullGen x ρ)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hf2, hdv_N b, hdv_N a, hdv_Lm_x]; ring
  have hS4 : (∑ γ : Fin 4, ∑ ρ : Fin 4,
      christoffelWithin SelfSimilarDoubleCone g x γ b ρ *
        christoffelWithin SelfSimilarDoubleCone g x ρ a γ) =
      (1 / 4 : ℝ) * (trN2 + (1 / 2 : ℝ) * m_a ^ 2) * dvCovec x a * dvCovec x b := by
    simp only [hchr_N]
    have h9 : (∑ γ : Fin 4, ∑ ρ : Fin 4,
        ((1 / 2 : ℝ) * (dvCovec x b * N γ ρ + dvCovec x ρ * N γ b +
          (1 / 2 : ℝ) * incomingNullGen x γ * M b ρ)) *
        ((1 / 2 : ℝ) * (dvCovec x a * N ρ γ + dvCovec x γ * N ρ a +
          (1 / 2 : ℝ) * incomingNullGen x ρ * M a γ))) =
        (1 / 4 : ℝ) * (dvCovec x a * dvCovec x b * trN2 +
          dvCovec x b * (∑ ρ : Fin 4, (∑ γ : Fin 4, dvCovec x γ * N γ ρ) * N ρ a) +
          (1 / 2 : ℝ) * dvCovec x b *
            (∑ γ : Fin 4, M a γ * (∑ ρ : Fin 4, N γ ρ * incomingNullGen x ρ)) +
          dvCovec x a * (∑ γ : Fin 4, (∑ ρ : Fin 4, dvCovec x ρ * N ρ γ) * N γ b) +
          (∑ γ : Fin 4, dvCovec x γ * N γ b) * (∑ ρ : Fin 4, dvCovec x ρ * N ρ a) +
          (1 / 2 : ℝ) * (∑ ρ : Fin 4, dvCovec x ρ * incomingNullGen x ρ) *
            (∑ γ : Fin 4, N γ b * M a γ) +
          (1 / 2 : ℝ) * dvCovec x a *
            (∑ ρ : Fin 4, M b ρ * (∑ γ : Fin 4, N ρ γ * incomingNullGen x γ)) +
          (1 / 2 : ℝ) * (∑ γ : Fin 4, dvCovec x γ * incomingNullGen x γ) *
            (∑ ρ : Fin 4, M b ρ * N ρ a) +
          (1 / 4 : ℝ) * (∑ ρ : Fin 4, M b ρ * incomingNullGen x ρ) *
            (∑ γ : Fin 4, M a γ * incomingNullGen x γ)) := by
      dsimp only [trN2]; simp only [Fin.sum_univ_four]; ring
    rw [h9]
    simp only [hdv_N, hN_Lm, hM_Lm, hdv_Lm_x]
    have ht1 : (∑ ρ : Fin 4, (-(m_a / 2) * dvCovec x ρ) * N ρ a) =
        -(m_a / 2) * (∑ ρ : Fin 4, dvCovec x ρ * N ρ a) := by
      simp only [Fin.sum_univ_four]; ring
    have ht2 : (∑ γ : Fin 4, M a γ * (-(m_a / 2) * incomingNullGen x γ)) =
        -(m_a / 2) * (∑ γ : Fin 4, M a γ * incomingNullGen x γ) := by
      simp only [Fin.sum_univ_four]; ring
    have ht3 : (∑ γ : Fin 4, (-(m_a / 2) * dvCovec x γ) * N γ b) =
        -(m_a / 2) * (∑ γ : Fin 4, dvCovec x γ * N γ b) := by
      simp only [Fin.sum_univ_four]; ring
    have ht4 : (∑ ρ : Fin 4, M b ρ * (-(m_a / 2) * incomingNullGen x ρ)) =
        -(m_a / 2) * (∑ ρ : Fin 4, M b ρ * incomingNullGen x ρ) := by
      simp only [Fin.sum_univ_four]; ring
    rw [ht1, ht2, ht3, ht4, hdv_N a, hdv_N b, hM_Lm a, hM_Lm b]
    ring
  dsimp only [K_g] at hS1 hS2
  rw [hS1, hS2, hS3, hS4]
  dsimp only [c_x]; ring

/-- **Step 2 of Non-Perturbative Incoming-Cone Vanishing (`1`-Jet Vanishing)**:
for any `C²` `v`-shift self-similar double-null vacuum metric `g` carrying incoming Fefferman–Graham
quadrupole seed data (`HasIncomingFGQuadrupoleData g ε`), every first intrinsic partial derivative
`∂^W_σ R_{μν}(y)` of `R = g - (η + ε • fgVDNLinearWave)` vanishes identically on `IncomingNullCone`. -/
theorem partialDerivWithin_remainder_eq_zero_on_incomingNullCone
    {g : Spacetime4 → MetricTensor4} (ε : ℝ)
    (hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g) (hIn : HasIncomingFGQuadrupoleData g ε) :
    ∀ y ∈ IncomingNullCone, ∀ μ ν σ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone
        (fun z => (g z - (minkowskiMetric + ε • fgVDNLinearWave z)) μ ν) σ y = 0 := by
  let K_g : Spacetime4 → MetricTensor4 := fun z => g z - minkowskiMetric
  let R : Spacetime4 → MetricTensor4 := fun z => g z - (minkowskiMetric + ε • fgVDNLinearWave z)
  have hK_pert := isVShiftDoubleNullLinearPerturbation_sub_minkowski (by norm_num : 1 ≤ 2) hgC2 hg
  have hR_pert := isVShiftDoubleNullLinearPerturbation_remainder (by norm_num : 1 ≤ 2) ε hgC2 hg
  have hK_in0 : ∀ z ∈ IncomingNullCone, K_g z = 0 :=
    sub_minkowski_eq_zero_on_incomingNullCone ε hgC2 hg hIn
  have hR_in0 : ∀ z ∈ IncomingNullCone, R z = 0 :=
    remainder_eq_zero_on_incomingNullCone ε hgC2 hg hIn
  have hRA0 : ∀ z ∈ IncomingNullCone, dnAlpha R z = 0 := by
    intro z hz; unfold dnAlpha; rw [hR_in0 z hz]; simp [bilinearEval]
  have hRQ0 : ∀ z ∈ IncomingNullCone, dnQvv R z = 0 := by
    intro z hz; unfold dnQvv; rw [hR_in0 z hz]; simp [bilinearEval]
  have hRS0 : ∀ i : Fin 3, ∀ z ∈ IncomingNullCone, dnShift R i z = 0 := by
    intro i z hz; unfold dnShift; rw [hR_in0 z hz]; simp [bilinearEval]
  have hRSp0 : ∀ i j : Fin 3, ∀ z ∈ IncomingNullCone, dnSphereMat R i j z = 0 := by
    intro i j z hz; unfold dnSphereMat; rw [hR_in0 z hz]; simp [bilinearEval]
  have hRT0 : ∀ z ∈ IncomingNullCone, dnTrG R z = 0 := by
    intro z hz; unfold dnTrG; simp only [hRSp0 _ _ z hz, Finset.sum_const_zero]
  have hRG0 : ∀ i j : Fin 3, ∀ z ∈ IncomingNullCone, dnGamma R i j z = 0 := by
    intro i j z hz; unfold dnGamma; simp [hRSp0 i j z hz, hRT0 z hz]
  -- 1. Incoming shear datum => dtWithin (dnGamma R i j) z = 0 and ∂^W_σ (dnGamma R i j) z = 0 on IncomingNullCone:
  have hdt_RG0 : ∀ i j : Fin 3, ∀ z ∈ IncomingNullCone, dtWithin (dnGamma R i j) z = 0 := by
    intro i j z hz
    have hz_cone := incomingNullCone_subset_selfSimilarDoubleCone hz
    have hout_Sp : ∀ a b : Fin 3,
        2 * dtWithin (dnSphereMat R a b) z =
          bilinearEval (outgoingNullDerivWithin R z) (sphereProjVec a z) (sphereProjVec b z) := by
      intro a b
      have htg := (partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
        ((contDiffOn_dnSphereMat hR_pert.cn a b).of_le (by norm_num)) (hRSp0 a b) hz).2.2.1
      rw [← htg]
      have hR1 : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun w => R w μ ν) SelfSimilarDoubleCone :=
        fun μ ν => (hR_pert.cn μ ν).of_le (by norm_num)
      have hP1 : ∀ m : Fin 3, ∀ μ : Fin 4,
          ContDiffOn ℝ 1 (fun w => sphereProjVec m w μ) SelfSimilarDoubleCone :=
        contDiffOn_sphereProjVec 1
      have hpd_sp : ∀ α : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone (dnSphereMat R a b) α z =
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              sphereProjVec a z μ *
                partialDerivWithin SelfSimilarDoubleCone (fun w => R w μ ν) α z *
                sphereProjVec b z ν := by
        intro α
        unfold dnSphereMat bilinearEval
        rw [partialDerivWithin_cone_fin4_sum_fn
          (fun μ => ContDiffOn.sum fun ν _ => ((hP1 a μ).mul (hR1 μ ν)).mul (hP1 b ν)) α z hz_cone]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [partialDerivWithin_cone_fin4_sum_fn
          (fun ν => ((hP1 a μ).mul (hR1 μ ν)).mul (hP1 b ν)) α z hz_cone]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [partialDerivWithin_cone_mul_fn ((hP1 a μ).mul (hR1 μ ν)) (hP1 b ν) α z hz_cone,
          partialDerivWithin_cone_mul_fn (hP1 a μ) (hR1 μ ν) α z hz_cone]
        have hRz : R z μ ν = 0 := by rw [hR_in0 z hz]; rfl
        rw [hRz]; ring
      dsimp only [R] at hpd_sp ⊢
      simp only [hpd_sp]
      unfold bilinearEval outgoingNullDerivWithin
      simp only [Matrix.of_apply, Fin.sum_univ_four]
      ring
    have hout_Tr : 2 * dtWithin (dnTrG R) z =
        ∑ k : Fin 3,
          bilinearEval (outgoingNullDerivWithin R z) (sphereProjVec k z) (sphereProjVec k z) := by
      unfold dnTrG dtWithin
      rw [partialDerivWithin_cone_fin3_sum_fn
        (fun k => (contDiffOn_dnSphereMat hR_pert.cn k k).of_le (by norm_num)) 0 z hz_cone]
      simp only [Fin.sum_univ_three, ← hout_Sp]
      unfold dtWithin; ring
    have hdt_P0 : partialDerivWithin SelfSimilarDoubleCone
        (fun w => sphereProjVec i w j.succ) 0 z = 0 := by
      refine eqOn_selfSimilarDoubleCone_of_interior
        (contDiffOn_partialDerivWithin_succ (n := 0) (contDiffOn_sphereProjVec 1 i j.succ) 0).continuousOn
        continuousOn_const ?_ z hz_cone
      intro w hw
      rw [partialDerivWithin_eq_partialDeriv_on_interior _ 0 hw]
      have hdr2 : DifferentiableAt ℝ spatialRadiusSq w :=
        (contDiffAt_spatialRadiusSq 1 w).differentiableAt one_ne_zero
      have hr2_ne : spatialRadiusSq w ≠ 0 := ne_of_gt hw.1
      have hrew : (fun q => sphereProjVec i q j.succ) =
          fun q => (if j = i then (1 : ℝ) else 0) - (q i.succ * q j.succ) / spatialRadiusSq q := by
        funext q; exact sphereProjVec_succ i j q
      have hquot_d : DifferentiableAt ℝ
          (fun q => (q i.succ * q j.succ) / spatialRadiusSq q) w := by
        simpa [div_eq_mul_inv] using
          ((differentiableAt_coord i.succ w).fun_mul (differentiableAt_coord j.succ w)).fun_mul
            (hdr2.inv hr2_ne)
      rw [hrew, partialDeriv_sub (differentiableAt_const _) hquot_d 0,
        partialDeriv_const,
        partialDeriv_div_fn ((differentiableAt_coord i.succ w).fun_mul (differentiableAt_coord j.succ w))
          hdr2 hr2_ne 0,
        partialDeriv_mul (differentiableAt_coord i.succ w) (differentiableAt_coord j.succ w) 0,
        partialDeriv_spatialRadiusSq_eq]
      have hne_i : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
      have hne_j : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp [partialDeriv_coord, hne_i, hne_j]
    have hdt_G : 2 * dtWithin (dnGamma R i j) z =
        bilinearEval (outgoingNullDerivWithin R z) (sphereProjVec i z) (sphereProjVec j z) -
        (1 / 2 : ℝ) *
          (∑ k : Fin 3,
            bilinearEval (outgoingNullDerivWithin R z) (sphereProjVec k z) (sphereProjVec k z)) *
          sphereProjVec i z j.succ := by
      unfold dnGamma dtWithin
      rw [partialDerivWithin_cone_sub_fn
        ((contDiffOn_dnSphereMat hR_pert.cn i j).of_le (by norm_num))
        ((contDiffOn_const.mul ((contDiffOn_dnTrG hR_pert.cn).of_le (by norm_num))).mul
          (contDiffOn_sphereProjVec 1 i j.succ)) 0 z hz_cone,
        partialDerivWithin_cone_mul_fn
          (contDiffOn_const.mul ((contDiffOn_dnTrG hR_pert.cn).of_le (by norm_num)))
          (contDiffOn_sphereProjVec 1 i j.succ) 0 z hz_cone,
        partialDerivWithin_cone_const_mul_fn (1 / 2 : ℝ)
          ((contDiffOn_dnTrG hR_pert.cn).of_le (by norm_num)) 0 z hz_cone,
        hdt_P0, mul_zero, add_zero]
      change 2 * (dtWithin (dnSphereMat R i j) z -
        (1 / 2 : ℝ) * dtWithin (dnTrG R) z * sphereProjVec i z j.succ) = _
      linear_combination hout_Sp i j - (1 / 2 : ℝ) * sphereProjVec i z j.succ * hout_Tr
    have hshear := hIn.2.2 z hz i j
    dsimp only at hshear
    have hout_R_split : ∀ a b : Fin 3,
        bilinearEval (outgoingNullDerivWithin R z) (sphereProjVec a z) (sphereProjVec b z) =
        bilinearEval (outgoingNullDerivWithin g z) (sphereProjVec a z) (sphereProjVec b z) -
        ε * bilinearEval (outgoingNullDerivWithin fgVDNLinearWave z)
          (sphereProjVec a z) (sphereProjVec b z) := by
      intro a b
      have hg1 : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun w => g w μ ν) SelfSimilarDoubleCone :=
        fun μ ν => (hgC2 μ ν).of_le (by norm_num)
      have hf1 : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun w => fgVDNLinearWave w μ ν) SelfSimilarDoubleCone :=
        (isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 1).cn
      have hpd_R : ∀ μ ν α : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone (fun w => R w μ ν) α z =
          partialDerivWithin SelfSimilarDoubleCone (fun w => g w μ ν) α z -
            ε * partialDerivWithin SelfSimilarDoubleCone (fun w => fgVDNLinearWave w μ ν) α z := by
        intro μ ν α
        have hr : (fun w => R w μ ν) = fun w => g w μ ν - (minkowskiMetric μ ν + ε * fgVDNLinearWave w μ ν) := by
          funext w; dsimp only [R]; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hr, partialDerivWithin_cone_sub_fn (hg1 μ ν)
            (contDiffOn_const.add (contDiffOn_const.mul (hf1 μ ν))) α z hz_cone,
          partialDerivWithin_cone_add_fn contDiffOn_const (contDiffOn_const.mul (hf1 μ ν)) α z hz_cone,
          partialDerivWithin_cone_const_mul_fn ε (hf1 μ ν) α z hz_cone,
          partialDerivWithin_const, zero_add]
      unfold bilinearEval outgoingNullDerivWithin
      simp only [Matrix.of_apply, hpd_R, Fin.sum_univ_four]
      ring
    have htr_fg0 : (∑ k : Fin 3,
        bilinearEval (outgoingNullDerivWithin fgVDNLinearWave z)
          (sphereProjVec k z) (sphereProjVec k z)) = 0 := by
      have hF_pert := isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 2
      have hF_in0 : ∀ w ∈ IncomingNullCone, fgVDNLinearWave w = 0 :=
        fun _ hw => fgVDNLinearWave_eq_zero_on_incomingNullCone hw
      have hF_Sp0 : ∀ k : Fin 3, ∀ w ∈ IncomingNullCone, dnSphereMat fgVDNLinearWave k k w = 0 := by
        intro k w hw; unfold dnSphereMat; rw [hF_in0 w hw]; simp [bilinearEval]
      have hout_F : ∀ k : Fin 3,
          bilinearEval (outgoingNullDerivWithin fgVDNLinearWave z)
            (sphereProjVec k z) (sphereProjVec k z) =
          2 * dtWithin (dnSphereMat fgVDNLinearWave k k) z := by
        intro k
        have htg := (partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
          ((contDiffOn_dnSphereMat hF_pert.cn k k).of_le (by norm_num)) (hF_Sp0 k) hz).2.2.1
        rw [← htg]
        have hF1 := (isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 1).cn
        have hP1 := contDiffOn_sphereProjVec 1
        have hpd_sp : ∀ α : Fin 4,
            partialDerivWithin SelfSimilarDoubleCone (dnSphereMat fgVDNLinearWave k k) α z =
              ∑ μ : Fin 4, ∑ ν : Fin 4,
                sphereProjVec k z μ *
                  partialDerivWithin SelfSimilarDoubleCone (fun w => fgVDNLinearWave w μ ν) α z *
                  sphereProjVec k z ν := by
          intro α
          unfold dnSphereMat bilinearEval
          rw [partialDerivWithin_cone_fin4_sum_fn
            (fun μ => ContDiffOn.sum fun ν _ => ((hP1 k μ).mul (hF1 μ ν)).mul (hP1 k ν)) α z hz_cone]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [partialDerivWithin_cone_fin4_sum_fn
            (fun ν => ((hP1 k μ).mul (hF1 μ ν)).mul (hP1 k ν)) α z hz_cone]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [partialDerivWithin_cone_mul_fn ((hP1 k μ).mul (hF1 μ ν)) (hP1 k ν) α z hz_cone,
            partialDerivWithin_cone_mul_fn (hP1 k μ) (hF1 μ ν) α z hz_cone]
          have hFz : fgVDNLinearWave z μ ν = 0 := by rw [hF_in0 z hz]; rfl
          rw [hFz]; ring
        simp only [hpd_sp]
        unfold bilinearEval outgoingNullDerivWithin
        simp only [Matrix.of_apply, Fin.sum_univ_four]
        ring
      simp only [hout_F]
      have hsum_dt : (∑ k : Fin 3, 2 * dtWithin (dnSphereMat fgVDNLinearWave k k) z) =
          2 * dtWithin (dnTrG fgVDNLinearWave) z := by
        unfold dnTrG dtWithin
        rw [partialDerivWithin_cone_fin3_sum_fn
          (fun k => (contDiffOn_dnSphereMat hF_pert.cn k k).of_le (by norm_num)) 0 z hz_cone]
        simp only [Fin.sum_univ_three]; ring
      rw [hsum_dt]
      unfold dtWithin
      rw [partialDerivWithin_cone_congr
        (fun w hw => dnTrG_fgVDNLinearWave_eq_zero hw.1) hz_cone 0,
        partialDerivWithin_const, mul_zero]
    simp only [hout_R_split] at hdt_G
    have htr_sub : (∑ k : Fin 3,
        (bilinearEval (outgoingNullDerivWithin g z) (sphereProjVec k z) (sphereProjVec k z) -
          ε * bilinearEval (outgoingNullDerivWithin fgVDNLinearWave z)
            (sphereProjVec k z) (sphereProjVec k z))) =
        (∑ k : Fin 3,
          bilinearEval (outgoingNullDerivWithin g z) (sphereProjVec k z) (sphereProjVec k z)) -
        ε * (∑ k : Fin 3,
          bilinearEval (outgoingNullDerivWithin fgVDNLinearWave z)
            (sphereProjVec k z) (sphereProjVec k z)) := by
      simp only [Fin.sum_univ_three]; ring
    rw [htr_sub, htr_fg0, mul_zero, sub_zero] at hdt_G
    linarith [hdt_G, hshear]
  have hpd_RG0 : ∀ i j : Fin 3, ∀ σ : Fin 4, ∀ z ∈ IncomingNullCone,
      partialDerivWithin SelfSimilarDoubleCone (dnGamma R i j) σ z = 0 := by
    intro i j σ z hz
    rw [(partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
      ((contDiffOn_dnGamma hR_pert.cn i j).of_le (by norm_num)) (hRG0 i j) hz).2.2.2 σ,
      hdt_RG0 i j z hz, mul_zero]
  have hPsiDiv0_all : ∀ z ∈ IncomingNullCone, dnPsiDiv R z = 0 := by
    intro z hz; unfold dnPsiDiv
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
      ((contDiffOn_dnShift hR_pert.cn i).of_le (by norm_num)) (hRS0 i) hz).2.1 i
  have hPsiCurl0_all : ∀ z ∈ IncomingNullCone, dnPsiCurl R z = 0 := by
    intro z hz; unfold dnPsiCurl
    refine Finset.sum_eq_zero fun k _ => ?_
    exact so3DerivWithin_eq_zero_on_incomingNullCone k
      ((contDiffOn_dnShift hR_pert.cn k).of_le (by norm_num)) (hRS0 k) hz
  -- 2. At every unit-radius incoming-cone point x ∈ IncomingNullCone ∩ W₁, evaluate dtWithin of α, trG, qvv and DRic(R)(L_+, P_i):
  have hUnit_atq : ∀ x, x ∈ IncomingNullCone → x ∈ UnitRadiusDoubleConeSlice →
      dtWithin (dnAlpha R) x = 0 ∧
      dtWithin (dnTrG R) x = 0 ∧
      dtWithin (dnQvv R) x = 0 ∧
      ∀ i : Fin 3,
        bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone R x)
          (outgoingNullGen x) (sphereProjVec i x) = 0 := by
    intro x hx_in hx_sl
    have hx_cone := incomingNullCone_subset_selfSimilarDoubleCone hx_in
    have hr_x : spatialRadius x = 1 := by rw [spatialRadius, hx_sl.1, Real.sqrt_one]
    have hx0 : x 0 = -1 := by rw [hx_in.2, hr_x]
    obtain ⟨c_x, hc_x⟩ :=
      linearizedRicciWithin_remainder_eq_dvCovec_mul_on_incomingNullCone ε hgC2 hg hIn hx_in
    have hDRic_in_out : bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone R x)
        (incomingNullGen x) (outgoingNullGen x) = 0 := by
      have hd : bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone R x)
          (incomingNullGen x) (outgoingNullGen x) =
          c_x * dotProduct (dvCovec x) (incomingNullGen x) *
            dotProduct (dvCovec x) (outgoingNullGen x) := by
        dsimp only [R]; unfold bilinearEval dotProduct; simp only [hc_x, Fin.sum_univ_four]; ring
      rw [hd, dvCovec_dot_incomingNullGen hx_in.1]; ring
    have hDRic_P : ∀ k m : Fin 3, bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone R x)
        (sphereProjVec k x) (sphereProjVec m x) = 0 := by
      intro k m
      have hd : bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone R x)
          (sphereProjVec k x) (sphereProjVec m x) =
          c_x * dotProduct (dvCovec x) (sphereProjVec k x) *
            dotProduct (dvCovec x) (sphereProjVec m x) := by
        dsimp only [R]; unfold bilinearEval dotProduct; simp only [hc_x, Fin.sum_univ_four]; ring
      rw [hd, dvCovec_dot_of_isSphereTangentVec (isSphereTangentVec_sphereProjVec k hx_in.1)]; ring
    have hDRic_out_P : ∀ i : Fin 3, bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone R x)
        (outgoingNullGen x) (sphereProjVec i x) = 0 := by
      intro i
      have hd : bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone R x)
          (outgoingNullGen x) (sphereProjVec i x) =
          c_x * dotProduct (dvCovec x) (outgoingNullGen x) *
            dotProduct (dvCovec x) (sphereProjVec i x) := by
        dsimp only [R]; unfold bilinearEval dotProduct; simp only [hc_x, Fin.sum_univ_four]; ring
      rw [hd, dvCovec_dot_of_isSphereTangentVec (isSphereTangentVec_sphereProjVec i hx_in.1)]; ring
    have hLap_RA0 : sphereLapWithin (dnAlpha R) x = 0 := by
      unfold sphereLapWithin
      refine Finset.sum_eq_zero fun k _ => ?_
      exact so3DerivWithin_eq_zero_on_incomingNullCone k
        (contDiffOn_so3DerivWithin (n := 1) k (contDiffOn_dnAlpha hR_pert.cn))
        (fun z hz => so3DerivWithin_eq_zero_on_incomingNullCone k
          ((contDiffOn_dnAlpha hR_pert.cn).of_le (by norm_num)) hRA0 hz)
        hx_in
    have hLap_RT0 : sphereLapWithin (dnTrG R) x = 0 := by
      unfold sphereLapWithin
      refine Finset.sum_eq_zero fun k _ => ?_
      exact so3DerivWithin_eq_zero_on_incomingNullCone k
        (contDiffOn_so3DerivWithin (n := 1) k (contDiffOn_dnTrG hR_pert.cn))
        (fun z hz => so3DerivWithin_eq_zero_on_incomingNullCone k
          ((contDiffOn_dnTrG hR_pert.cn).of_le (by norm_num)) hRT0 hz)
        hx_in
    have hdt_RA_x : dtWithin (dnAlpha R) x = 0 := by
      have hid := linearizedRicciWithin_in_out_unit hR_pert x hx_sl
      rw [hDRic_in_out, hx0, hLap_RA0, hPsiDiv0_all x hx_in] at hid
      linarith
    have hdiv2_RG_x : (∑ j : Fin 3, ∑ k : Fin 3,
        partialDerivWithin SelfSimilarDoubleCone
          (partialDerivWithin SelfSimilarDoubleCone (dnGamma R k j) k.succ) j.succ x) = 0 := by
      have hterm : ∀ j k : Fin 3,
          partialDerivWithin SelfSimilarDoubleCone
            (partialDerivWithin SelfSimilarDoubleCone (dnGamma R k j) k.succ) j.succ x =
          x j.succ * x k.succ * dt2Within (dnGamma R k j) x := by
        intro j k
        have hf1 : ContDiffOn ℝ 1
            (partialDerivWithin SelfSimilarDoubleCone (dnGamma R k j) k.succ)
            SelfSimilarDoubleCone :=
          contDiffOn_partialDerivWithin_succ (n := 1) (contDiffOn_dnGamma hR_pert.cn k j) k.succ
        rw [(partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
          hf1 (hpd_RG0 k j k.succ) hx_in).2.2.2 j.succ]
        unfold dtWithin
        rw [partialDerivWithin_cone_comm (contDiffOn_dnGamma hR_pert.cn k j) k.succ 0 x hx_cone]
        have hdt1 : ContDiffOn ℝ 1 (dtWithin (dnGamma R k j)) SelfSimilarDoubleCone :=
          contDiffOn_dtWithin (n := 1) (contDiffOn_dnGamma hR_pert.cn k j)
        change 2 * dvCovec x j.succ *
          partialDerivWithin SelfSimilarDoubleCone (dtWithin (dnGamma R k j)) k.succ x = _
        rw [(partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
          hdt1 (hdt_RG0 k j) hx_in).2.2.2 k.succ]
        have hdv_succ : ∀ m : Fin 3, 2 * dvCovec x m.succ = x m.succ := by
          intro m; fin_cases m <;> simp [dvCovec, hr_x] <;> ring
        rw [← mul_assoc, hdv_succ j]
        unfold dt2Within dtWithin
        rw [← mul_assoc (x j.succ), mul_assoc (x j.succ) 2, hdv_succ k]
      simp only [hterm]
      have htan_all : ∀ y ∈ SelfSimilarDoubleCone,
          (∑ j : Fin 3, ∑ k : Fin 3, y j.succ * y k.succ * dnGamma R k j y) = 0 := by
        intro y hy
        refine Finset.sum_eq_zero fun j _ => ?_
        have ht := dnGamma_tangent R hy.1 j
        simp only [Fin.sum_univ_three, fin3_succ_zero, fin3_succ_one, fin3_succ_two]
        linear_combination y j.succ * ht
      have hdt_coord_succ : ∀ m : Fin 3, ∀ y ∈ SelfSimilarDoubleCone,
          partialDerivWithin SelfSimilarDoubleCone (fun w => w m.succ) 0 y = 0 := by
        intro m y hy
        rw [partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone y hy) m.succ 0]
        have hne : (0 : Fin 4) ≠ m.succ := (Fin.succ_ne_zero m).symm
        simp [hne]
      have hdt1_tan : ∀ y ∈ SelfSimilarDoubleCone,
          (∑ j : Fin 3, ∑ k : Fin 3, y j.succ * y k.succ * dtWithin (dnGamma R k j) y) = 0 := by
        intro y hy
        have hp0 : partialDerivWithin SelfSimilarDoubleCone
            (fun w => ∑ j : Fin 3, ∑ k : Fin 3, w j.succ * w k.succ * dnGamma R k j w) 0 y = 0 := by
          rw [partialDerivWithin_cone_congr htan_all hy 0, partialDerivWithin_const]
        have hG1 : ∀ k j, ContDiffOn ℝ 1 (dnGamma R k j) SelfSimilarDoubleCone :=
          fun k j => (contDiffOn_dnGamma hR_pert.cn k j).of_le (by norm_num)
        rw [partialDerivWithin_cone_fin3_sum_fn
          (fun j => ContDiffOn.sum fun k _ =>
            ((contDiffOn_coord 1 j.succ).mul (contDiffOn_coord 1 k.succ)).mul (hG1 k j))
          0 y hy] at hp0
        have hexp : ∀ j : Fin 3,
            partialDerivWithin SelfSimilarDoubleCone
              (fun w => ∑ k : Fin 3, w j.succ * w k.succ * dnGamma R k j w) 0 y =
            ∑ k : Fin 3, y j.succ * y k.succ * dtWithin (dnGamma R k j) y := by
          intro j
          rw [partialDerivWithin_cone_fin3_sum_fn
            (fun k => ((contDiffOn_coord 1 j.succ).mul (contDiffOn_coord 1 k.succ)).mul (hG1 k j))
            0 y hy]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [partialDerivWithin_cone_mul_fn
              ((contDiffOn_coord 1 j.succ).mul (contDiffOn_coord 1 k.succ)) (hG1 k j) 0 y hy,
            partialDerivWithin_cone_mul_fn (contDiffOn_coord 1 j.succ) (contDiffOn_coord 1 k.succ)
              0 y hy,
            hdt_coord_succ j y hy, hdt_coord_succ k y hy]
          unfold dtWithin; ring
        simpa only [hexp] using hp0
      have hp0_2 : partialDerivWithin SelfSimilarDoubleCone
          (fun w => ∑ j : Fin 3, ∑ k : Fin 3,
            w j.succ * w k.succ * dtWithin (dnGamma R k j) w) 0 x = 0 := by
        rw [partialDerivWithin_cone_congr hdt1_tan hx_cone 0, partialDerivWithin_const]
      have hdG1 : ∀ k j, ContDiffOn ℝ 1 (dtWithin (dnGamma R k j)) SelfSimilarDoubleCone :=
        fun k j => contDiffOn_dtWithin (n := 1) (contDiffOn_dnGamma hR_pert.cn k j)
      rw [partialDerivWithin_cone_fin3_sum_fn
        (fun j => ContDiffOn.sum fun k _ =>
          ((contDiffOn_coord 1 j.succ).mul (contDiffOn_coord 1 k.succ)).mul (hdG1 k j))
        0 x hx_cone] at hp0_2
      have hexp2 : ∀ j : Fin 3,
          partialDerivWithin SelfSimilarDoubleCone
            (fun w => ∑ k : Fin 3, w j.succ * w k.succ * dtWithin (dnGamma R k j) w) 0 x =
          ∑ k : Fin 3, x j.succ * x k.succ * dt2Within (dnGamma R k j) x := by
        intro j
        rw [partialDerivWithin_cone_fin3_sum_fn
          (fun k => ((contDiffOn_coord 1 j.succ).mul (contDiffOn_coord 1 k.succ)).mul (hdG1 k j))
          0 x hx_cone]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [partialDerivWithin_cone_mul_fn
            ((contDiffOn_coord 1 j.succ).mul (contDiffOn_coord 1 k.succ)) (hdG1 k j) 0 x hx_cone,
          partialDerivWithin_cone_mul_fn (contDiffOn_coord 1 j.succ) (contDiffOn_coord 1 k.succ)
            0 x hx_cone,
          hdt_coord_succ j x hx_cone, hdt_coord_succ k x hx_cone]
        unfold dt2Within; ring
      simpa only [hexp2] using hp0_2
    have hdt_RT_x : dtWithin (dnTrG R) x = 0 := by
      have hid := linearizedRicciWithin_sphereTrace_unit hR_pert x hx_sl
      have hlhs0 : (∑ k : Fin 3, bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone R x)
          (sphereProjVec k x) (sphereProjVec k x)) = 0 :=
        Finset.sum_eq_zero fun k _ => hDRic_P k k
      rw [hlhs0, hx0, hRT0 x hx_in, hLap_RT0, hRA0 x hx_in, hLap_RA0, hRQ0 x hx_in,
        hPsiDiv0_all x hx_in, hdiv2_RG_x] at hid
      linarith
    have hdt_RQ_x : dtWithin (dnQvv R) x = 0 := by
      have hQeq : ∀ y ∈ SelfSimilarDoubleCone, dnQvv R y =
          bilinearEval (g y) (incomingNullGen y) (outgoingNullGen y) *
            ∑ i : Fin 3, eikonalTangentVec g y i.succ * dnShift K_g i y := by
        intro y hy
        have hfg0 := fgVDNLinearWave_quad_outgoingNullGen hy.1
        rw [← bilinearEval_eq_dotProduct_mulVec] at hfg0
        have hrq : dnQvv R y = dnQvv K_g y := by
          unfold dnQvv
          unfold bilinearEval at hfg0 ⊢
          have hval : ∀ p q : Fin 4, R y p q = K_g y p q - ε * fgVDNLinearWave y p q := by
            intro p q; dsimp only [R, K_g]
            simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
          simp only [hval, Fin.sum_univ_four] at hfg0 ⊢
          linear_combination -ε * hfg0
        rw [hrq, dnQvv_eq_eikonalTangentVec hg hy]
      unfold dtWithin
      rw [partialDerivWithin_cone_congr hQeq hx_cone 0]
      have hL_c1 : ContDiffOn ℝ 1
          (fun y => bilinearEval (g y) (incomingNullGen y) (outgoingNullGen y))
          SelfSimilarDoubleCone :=
        contDiffOn_bilinearEval (fun p q => (hgC2 p q).of_le (by norm_num))
          (contDiffOn_incomingNullGen 1) (contDiffOn_outgoingNullGen 1)
      have hdu1 : ∀ ν : Fin 4, ContDiffOn ℝ 1 (fun y => duCovec y ν) SelfSimilarDoubleCone := by
        intro ν; fin_cases ν
        · simp only [fin4_mk_zero, duCovec, fin4Select_zero]; exact contDiffOn_const
        · simp only [fin4_mk_one, duCovec, fin4Select_one]
          exact (contDiffOn_coord 1 1).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius 1))
            fun y hy => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hy.1))
        · simp only [fin4_mk_two, duCovec, fin4Select_two]
          exact (contDiffOn_coord 1 2).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius 1))
            fun y hy => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hy.1))
        · simp only [fin4_mk_three, duCovec, fin4Select_three]
          exact (contDiffOn_coord 1 3).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius 1))
            fun y hy => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hy.1))
      have hY_c1 : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun y => eikonalTangentVec g y i.succ)
          SelfSimilarDoubleCone := by
        intro i
        have hrew : (fun y => eikonalTangentVec g y i.succ) =
            fun y => ∑ j : Fin 3, (∑ ν : Fin 4, (g y)⁻¹ j.succ ν * duCovec y ν) *
              sphereProjVec j y i.succ := by
          funext y; simp [eikonalTangentVec, Matrix.mulVec, dotProduct]
        rw [hrew]
        exact ContDiffOn.sum fun j _ =>
          (ContDiffOn.sum fun ν _ =>
            ((contDiffOn_metric_inv_of_vacuum hgC2 hg j.succ ν).of_le (by norm_num)).mul (hdu1 ν)).mul
            (contDiffOn_sphereProjVec 1 j i.succ)
      have hS_c1 : ∀ i : Fin 3, ContDiffOn ℝ 1 (dnShift K_g i) SelfSimilarDoubleCone :=
        fun i => (contDiffOn_dnShift hK_pert.cn i).of_le (by norm_num)
      have hY_x0 : ∀ i : Fin 3, eikonalTangentVec g x i.succ = 0 := by
        intro i
        rw [eikonalTangentVec_eq_sub_minkowski hx_in.1 i]
        have hgx : g x = minkowskiMetric := by
          ext p q; have h := congrFun (congrFun (hK_in0 x hx_in) p) q
          dsimp only [K_g] at h; simp at h; linarith
        simp [hgx, minkowskiMetric_inv]
      have hS_x0 : ∀ i : Fin 3, dnShift K_g i x = 0 := by
        intro i; unfold dnShift; rw [hK_in0 x hx_in]; simp [bilinearEval]
      rw [partialDerivWithin_cone_mul_fn hL_c1
        (ContDiffOn.sum fun i _ => (hY_c1 i).mul (hS_c1 i)) 0 x hx_cone]
      have hsum_x0 : (∑ i : Fin 3, eikonalTangentVec g x i.succ * dnShift K_g i x) = 0 := by
        simp [hY_x0]
      rw [hsum_x0, mul_zero, zero_add,
        partialDerivWithin_cone_fin3_sum_fn (fun i => (hY_c1 i).mul (hS_c1 i)) 0 x hx_cone]
      have hds0 : (∑ i : Fin 3,
          partialDerivWithin SelfSimilarDoubleCone
            (fun y => eikonalTangentVec g y i.succ * dnShift K_g i y) 0 x) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [partialDerivWithin_cone_mul_fn (hY_c1 i) (hS_c1 i) 0 x hx_cone, hY_x0 i, hS_x0 i]
        ring
      rw [hds0, mul_zero]
    exact ⟨hdt_RA_x, hdt_RT_x, hdt_RQ_x, hDRic_out_P⟩
  -- 3. Deduce dtWithin (dnShift R i) x = 0 and dtWithin (fun z => R z μ ν) x = 0 on IncomingNullCone ∩ W₁:
  have hUnit_dt_R0 : ∀ x, x ∈ IncomingNullCone → x ∈ UnitRadiusDoubleConeSlice →
      ∀ μ ν : Fin 4, dtWithin (fun z => R z μ ν) x = 0 := by
    intro x hx_in hx_sl μ ν
    have hx_cone := incomingNullCone_subset_selfSimilarDoubleCone hx_in
    have hr_x : spatialRadius x = 1 := by rw [spatialRadius, hx_sl.1, Real.sqrt_one]
    have hx0 : x 0 = -1 := by rw [hx_in.2, hr_x]
    obtain ⟨hdtA, hdtT, hdtQ, hDRic_outP⟩ := hUnit_atq x hx_in hx_sl
    have hdtS : ∀ i : Fin 3, dtWithin (dnShift R i) x = 0 := by
      intro i
      have hid := linearizedRicciWithin_out_proj_unit hR_pert i x hx_sl
      have hP_dtA0 : sphereProjDerivWithin i (dtWithin (dnAlpha R)) x = 0 :=
        sphereProjDerivWithin_eq_zero_on_incomingUnitSphere i
          (contDiffOn_dtWithin (n := 1) (contDiffOn_dnAlpha hR_pert.cn))
          (fun w hw1 hw2 => (hUnit_atq w hw1 hw2).1) hx_in hx_sl
      have hP_A0 : sphereProjDerivWithin i (dnAlpha R) x = 0 :=
        (partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
          ((contDiffOn_dnAlpha hR_pert.cn).of_le (by norm_num)) hRA0 hx_in).2.1 i
      have hP_dtT0 : sphereProjDerivWithin i (dtWithin (dnTrG R)) x = 0 :=
        sphereProjDerivWithin_eq_zero_on_incomingUnitSphere i
          (contDiffOn_dtWithin (n := 1) (contDiffOn_dnTrG hR_pert.cn))
          (fun w hw1 hw2 => (hUnit_atq w hw1 hw2).2.1) hx_in hx_sl
      have hP_dtG0 : ∀ k : Fin 3, sphereProjDerivWithin k (dtWithin (dnGamma R k i)) x = 0 :=
        fun k => sphereProjDerivWithin_eq_zero_on_incomingUnitSphere k
          (contDiffOn_dtWithin (n := 1) (contDiffOn_dnGamma hR_pert.cn k i))
          (fun w hw1 _ => hdt_RG0 k i w hw1) hx_in hx_sl
      have hO_curl0 : so3DerivWithin i (dnPsiCurl R) x = 0 :=
        so3DerivWithin_eq_zero_on_incomingNullCone i
          (contDiffOn_dnPsiCurl (n := 1) hR_pert.cn) hPsiCurl0_all hx_in
      have hsum_P_dtG0 : (∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (dnGamma R k i)) x) = 0 :=
        Finset.sum_eq_zero fun k _ => hP_dtG0 k
      rw [hDRic_outP i, hx0, hRS0 i x hx_in, hO_curl0, hP_dtA0, hP_A0, hP_dtT0, hsum_P_dtG0] at hid
      linarith
    have hdtSp : ∀ i j : Fin 3, dtWithin (dnSphereMat R i j) x = 0 := by
      intro i j
      have hSp_eq : ∀ w ∈ SelfSimilarDoubleCone,
          dnSphereMat R i j w =
            dnGamma R i j w + ((1 / 2 : ℝ) * sphereProjVec i w j.succ) * dnTrG R w := by
        intro w _; unfold dnGamma; ring
      unfold dtWithin
      rw [partialDerivWithin_cone_congr hSp_eq hx_cone 0,
        partialDerivWithin_cone_add_fn
          ((contDiffOn_dnGamma hR_pert.cn i j).of_le (by norm_num))
          ((contDiffOn_const.mul (contDiffOn_sphereProjVec 1 i j.succ)).mul
            ((contDiffOn_dnTrG hR_pert.cn).of_le (by norm_num)))
          0 x hx_cone,
        partialDerivWithin_cone_mul_fn
          (contDiffOn_const.mul (contDiffOn_sphereProjVec 1 i j.succ))
          ((contDiffOn_dnTrG hR_pert.cn).of_le (by norm_num)) 0 x hx_cone]
      change dtWithin (dnGamma R i j) x +
        (partialDerivWithin SelfSimilarDoubleCone _ 0 x * dnTrG R x +
          ((1 / 2 : ℝ) * sphereProjVec i x j.succ) * dtWithin (dnTrG R) x) = 0
      rw [hdt_RG0 i j x hx_in, hRT0 x hx_in, hdtT]
      ring
    -- Reconstruct R w μ ν via matrix_entry_eq_null_sphereProj_frame and differentiate wrt w 0 at x!
    have hdu1 : ∀ κ : Fin 4, ContDiffOn ℝ 1 (fun w => duCovec w κ) SelfSimilarDoubleCone := by
      intro κ; fin_cases κ
      · simp only [fin4_mk_zero, duCovec, fin4Select_zero]; exact contDiffOn_const
      · simp only [fin4_mk_one, duCovec, fin4Select_one]
        exact (contDiffOn_coord 1 1).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius 1))
          fun w hw => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hw.1))
      · simp only [fin4_mk_two, duCovec, fin4Select_two]
        exact (contDiffOn_coord 1 2).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius 1))
          fun w hw => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hw.1))
      · simp only [fin4_mk_three, duCovec, fin4Select_three]
        exact (contDiffOn_coord 1 3).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius 1))
          fun w hw => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hw.1))
    have hdv1 : ∀ κ : Fin 4, ContDiffOn ℝ 1 (fun w => dvCovec w κ) SelfSimilarDoubleCone := by
      intro κ; fin_cases κ
      · simp only [fin4_mk_zero, dvCovec, fin4Select_zero]; exact contDiffOn_const
      · simp only [fin4_mk_one, dvCovec, fin4Select_one]
        exact (contDiffOn_coord 1 1).div (contDiffOn_const.mul (contDiffOn_spatialRadius 1))
          fun w hw => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hw.1))
      · simp only [fin4_mk_two, dvCovec, fin4Select_two]
        exact (contDiffOn_coord 1 2).div (contDiffOn_const.mul (contDiffOn_spatialRadius 1))
          fun w hw => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hw.1))
      · simp only [fin4_mk_three, dvCovec, fin4Select_three]
        exact (contDiffOn_coord 1 3).div (contDiffOn_const.mul (contDiffOn_spatialRadius 1))
          fun w hw => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hw.1))
    have hmul_zero_dt : ∀ {f s : Spacetime4 → ℝ},
        ContDiffOn ℝ 1 f SelfSimilarDoubleCone →
        ContDiffOn ℝ 1 s SelfSimilarDoubleCone →
        s x = 0 → dtWithin s x = 0 →
        partialDerivWithin SelfSimilarDoubleCone (fun w => f w * s w) 0 x = 0 := by
      intro f s hf hs hs0 hds0
      rw [partialDerivWithin_cone_mul_fn hf hs 0 x hx_cone, hs0]
      change _ * 0 + f x * dtWithin s x = 0
      rw [hds0]; ring
    have hR_frame : ∀ w ∈ SelfSimilarDoubleCone,
        R w μ ν =
          ((-4 : ℝ) * (duCovec w μ * dvCovec w ν + dvCovec w μ * duCovec w ν)) * dnAlpha R w +
          (dvCovec w μ * dvCovec w ν) * dnQvv R w +
          (∑ i : Fin 3,
            (-((if i.succ = ν then (1 : ℝ) else 0) * dvCovec w μ +
              (if i.succ = μ then (1 : ℝ) else 0) * dvCovec w ν)) * dnShift R i w) +
          (∑ i : Fin 3, ∑ j : Fin 3,
            ((if i.succ = μ then (1 : ℝ) else 0) * (if j.succ = ν then (1 : ℝ) else 0)) *
              dnSphereMat R i j w) := by
      intro w hw
      dsimp only [R]
      rw [matrix_entry_eq_null_sphereProj_frame hw.1 (hR_pert.symm w hw)
        (hR_pert.null_in w hw) (hR_pert.orth_in w hw) μ ν]
      unfold dnAlpha dnQvv dnShift dnSphereMat
      simp only [Fin.sum_univ_three]
      ring
    unfold dtWithin
    rw [partialDerivWithin_cone_congr hR_frame hx_cone 0]
    let t1 := fun w => ((-4 : ℝ) * (duCovec w μ * dvCovec w ν + dvCovec w μ * duCovec w ν)) * dnAlpha R w
    let t2 := fun w => (dvCovec w μ * dvCovec w ν) * dnQvv R w
    let t3 := fun (i : Fin 3) w =>
      (-((if i.succ = ν then (1 : ℝ) else 0) * dvCovec w μ +
        (if i.succ = μ then (1 : ℝ) else 0) * dvCovec w ν)) * dnShift R i w
    let t4 := fun (i j : Fin 3) w =>
      ((if i.succ = μ then (1 : ℝ) else 0) * (if j.succ = ν then (1 : ℝ) else 0)) *
        dnSphereMat R i j w
    have hc_t1 : ContDiffOn ℝ 1 t1 SelfSimilarDoubleCone :=
      (contDiffOn_const.mul (((hdu1 μ).mul (hdv1 ν)).add ((hdv1 μ).mul (hdu1 ν)))).mul
        ((contDiffOn_dnAlpha hR_pert.cn).of_le (by norm_num))
    have hc_t2 : ContDiffOn ℝ 1 t2 SelfSimilarDoubleCone :=
      ((hdv1 μ).mul (hdv1 ν)).mul ((contDiffOn_dnQvv hR_pert.cn).of_le (by norm_num))
    have hc_t3 : ∀ i : Fin 3, ContDiffOn ℝ 1 (t3 i) SelfSimilarDoubleCone := fun i =>
      ((contDiffOn_const.mul (hdv1 μ)).add (contDiffOn_const.mul (hdv1 ν))).neg.mul
        ((contDiffOn_dnShift hR_pert.cn i).of_le (by norm_num))
    have hc_t4 : ∀ i j : Fin 3, ContDiffOn ℝ 1 (t4 i j) SelfSimilarDoubleCone := fun i j =>
      contDiffOn_const.mul ((contDiffOn_dnSphereMat hR_pert.cn i j).of_le (by norm_num))
    change partialDerivWithin SelfSimilarDoubleCone
      (fun w => ((t1 w + t2 w) + ∑ i : Fin 3, t3 i w) + ∑ i : Fin 3, ∑ j : Fin 3, t4 i j w) 0 x = 0
    rw [partialDerivWithin_cone_add_fn
        ((hc_t1.add hc_t2).add (ContDiffOn.sum fun i _ => hc_t3 i))
        (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => hc_t4 i j) 0 x hx_cone,
      partialDerivWithin_cone_add_fn (hc_t1.add hc_t2)
        (ContDiffOn.sum fun i _ => hc_t3 i) 0 x hx_cone,
      partialDerivWithin_cone_add_fn hc_t1 hc_t2 0 x hx_cone,
      partialDerivWithin_cone_fin3_sum_fn hc_t3 0 x hx_cone,
      partialDerivWithin_cone_fin3_sum_fn
        (fun i => ContDiffOn.sum fun j _ => hc_t4 i j) 0 x hx_cone]
    have hd1 : partialDerivWithin SelfSimilarDoubleCone t1 0 x = 0 :=
      hmul_zero_dt (contDiffOn_const.mul (((hdu1 μ).mul (hdv1 ν)).add ((hdv1 μ).mul (hdu1 ν))))
        ((contDiffOn_dnAlpha hR_pert.cn).of_le (by norm_num)) (hRA0 x hx_in) hdtA
    have hd2 : partialDerivWithin SelfSimilarDoubleCone t2 0 x = 0 :=
      hmul_zero_dt ((hdv1 μ).mul (hdv1 ν))
        ((contDiffOn_dnQvv hR_pert.cn).of_le (by norm_num)) (hRQ0 x hx_in) hdtQ
    have hd3 : ∀ i : Fin 3, partialDerivWithin SelfSimilarDoubleCone (t3 i) 0 x = 0 := fun i =>
      hmul_zero_dt (((contDiffOn_const.mul (hdv1 μ)).add (contDiffOn_const.mul (hdv1 ν))).neg)
        ((contDiffOn_dnShift hR_pert.cn i).of_le (by norm_num)) (hRS0 i x hx_in) (hdtS i)
    have hd4 : ∀ i : Fin 3,
        partialDerivWithin SelfSimilarDoubleCone (fun w => ∑ j : Fin 3, t4 i j w) 0 x = 0 := by
      intro i
      rw [partialDerivWithin_cone_fin3_sum_fn (hc_t4 i) 0 x hx_cone]
      exact Finset.sum_eq_zero fun j _ =>
        hmul_zero_dt contDiffOn_const
          ((contDiffOn_dnSphereMat hR_pert.cn i j).of_le (by norm_num))
          (hRSp0 i j x hx_in) (hdtSp i j)
    rw [hd1, hd2,
      Finset.sum_eq_zero (fun i _ => hd3 i),
      Finset.sum_eq_zero (fun i _ => hd4 i)]
    ring
  -- 4. Extend from IncomingNullCone ∩ W₁ to all y ∈ IncomingNullCone by (-1)-homogeneity and Tangential Gradient Lemma:
  intro y hy μ ν σ
  obtain ⟨hx_in, hx_sl⟩ := inv_spatialRadius_smul_mem_incomingUnitSphere hy
  let x := (spatialRadius y)⁻¹ • y
  have hr_pos : 0 < spatialRadius y := Real.sqrt_pos.mpr hy.1
  have hr_ne : spatialRadius y ≠ 0 := ne_of_gt hr_pos
  have hx_cone := incomingNullCone_subset_selfSimilarDoubleCone hx_in
  have hscale := partialDerivWithin_smul_of_isZeroHomogOnCone
    ((hR_pert.cn μ ν).of_le (by norm_num))
    (isZeroHomogOnCone_entry_of_perturbation hR_pert μ ν)
    hx_cone hr_pos 0
  have hcx_eq : spatialRadius y • x = y := smul_inv_smul₀ hr_ne y
  rw [hcx_eq] at hscale
  have hdt_x0 : partialDerivWithin SelfSimilarDoubleCone (fun z => R z μ ν) 0 x = 0 :=
    hUnit_dt_R0 x hx_in hx_sl μ ν
  rw [hdt_x0] at hscale
  have hdt_y0 : dtWithin (fun z => R z μ ν) y = 0 :=
    (mul_eq_zero.mp hscale.symm).resolve_left hr_ne
  have hR_entry0 : ∀ z ∈ IncomingNullCone, R z μ ν = 0 := by
    intro z hz; rw [hR_in0 z hz]; rfl
  rw [(partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
    ((hR_pert.cn μ ν).of_le (by norm_num)) hR_entry0 hy).2.2.2 σ,
    hdt_y0, mul_zero]

/-- Complete `1`-jet vanishing of all double-null frame scalars of `R = g - (η + ε • fgVDNLinearWave)`
along `IncomingNullCone` for any `C²` `v`-shift double-null vacuum metric `g` with incoming
Fefferman–Graham quadrupole data. -/
theorem remainder_frame_1jet_eq_zero_on_incomingNullCone
    {g : Spacetime4 → MetricTensor4} (ε : ℝ)
    (hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g) (hIn : HasIncomingFGQuadrupoleData g ε) :
    let R := fun z => g z - (minkowskiMetric + ε • fgVDNLinearWave z)
    ∀ x ∈ IncomingNullCone,
      dnAlpha R x = 0 ∧
      dnQvv R x = 0 ∧
      dnTrG R x = 0 ∧
      (∀ i : Fin 3, dnShift R i x = 0) ∧
      (∀ i j : Fin 3, dnGamma R i j x = 0) ∧
      (∀ σ : Fin 4, partialDerivWithin SelfSimilarDoubleCone (dnAlpha R) σ x = 0) ∧
      (∀ σ : Fin 4, partialDerivWithin SelfSimilarDoubleCone (dnQvv R) σ x = 0) ∧
      (∀ σ : Fin 4, partialDerivWithin SelfSimilarDoubleCone (dnTrG R) σ x = 0) ∧
      (∀ i : Fin 3, ∀ σ : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone (dnShift R i) σ x = 0) ∧
      (∀ i j : Fin 3, ∀ σ : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone (dnGamma R i j) σ x = 0) := by
  intro R x hx
  have hx_cone := incomingNullCone_subset_selfSimilarDoubleCone hx
  have hR0 := remainder_eq_zero_on_incomingNullCone ε hgC2 hg hIn
  have hdR0 := partialDerivWithin_remainder_eq_zero_on_incomingNullCone ε hgC2 hg hIn
  have hR_pert := isVShiftDoubleNullLinearPerturbation_remainder (by norm_num : 1 ≤ 2) ε hgC2 hg
  have hR1 : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun z => R z μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (hR_pert.cn μ ν).of_le (by norm_num)
  have hbil_pd0 : ∀ (V W : Spacetime4 → Spacetime4) (σ : Fin 4),
      (∀ μ : Fin 4, ContDiffOn ℝ 1 (fun z => V z μ) SelfSimilarDoubleCone) →
      (∀ ν : Fin 4, ContDiffOn ℝ 1 (fun z => W z ν) SelfSimilarDoubleCone) →
      partialDerivWithin SelfSimilarDoubleCone
        (fun z => bilinearEval (R z) (V z) (W z)) σ x = 0 := by
    intro V W σ hV hW
    unfold bilinearEval
    rw [partialDerivWithin_cone_fin4_sum_fn
      (fun μ => ContDiffOn.sum fun ν _ => ((hV μ).mul (hR1 μ ν)).mul (hW ν)) σ x hx_cone]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [partialDerivWithin_cone_fin4_sum_fn
      (fun ν => ((hV μ).mul (hR1 μ ν)).mul (hW ν)) σ x hx_cone]
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [partialDerivWithin_cone_mul_fn ((hV μ).mul (hR1 μ ν)) (hW ν) σ x hx_cone,
      partialDerivWithin_cone_mul_fn (hV μ) (hR1 μ ν) σ x hx_cone]
    have hRx : R x μ ν = 0 := by have h := hR0 x hx; change R x = 0 at h; rw [h]; rfl
    have hdRx : partialDerivWithin SelfSimilarDoubleCone (fun z => R z μ ν) σ x = 0 :=
      hdR0 x hx μ ν σ
    rw [hRx, hdRx]; ring
  have hRx_mat : R x = 0 := hR0 x hx
  have hA0 : dnAlpha R x = 0 := by unfold dnAlpha; rw [hRx_mat]; simp [bilinearEval]
  have hQ0 : dnQvv R x = 0 := by unfold dnQvv; rw [hRx_mat]; simp [bilinearEval]
  have hSp0 : ∀ i j : Fin 3, dnSphereMat R i j x = 0 := by
    intro i j; unfold dnSphereMat; rw [hRx_mat]; simp [bilinearEval]
  have hT0 : dnTrG R x = 0 := by unfold dnTrG; simp only [hSp0, Finset.sum_const_zero]
  have hS0 : ∀ i : Fin 3, dnShift R i x = 0 := by
    intro i; unfold dnShift; rw [hRx_mat]; simp [bilinearEval]
  have hG0 : ∀ i j : Fin 3, dnGamma R i j x = 0 := by
    intro i j; unfold dnGamma; simp [hSp0 i j, hT0]
  have hdA0 : ∀ σ : Fin 4, partialDerivWithin SelfSimilarDoubleCone (dnAlpha R) σ x = 0 := by
    intro σ; unfold dnAlpha
    rw [partialDerivWithin_cone_const_mul_fn (-(1 / 4 : ℝ))
      (contDiffOn_bilinearEval hR1 (contDiffOn_incomingNullGen 1) (contDiffOn_outgoingNullGen 1))
      σ x hx_cone,
      hbil_pd0 _ _ σ (contDiffOn_incomingNullGen 1) (contDiffOn_outgoingNullGen 1), mul_zero]
  have hdQ0 : ∀ σ : Fin 4, partialDerivWithin SelfSimilarDoubleCone (dnQvv R) σ x = 0 :=
    fun σ => hbil_pd0 _ _ σ (contDiffOn_outgoingNullGen 1) (contDiffOn_outgoingNullGen 1)
  have hdSp0 : ∀ i j : Fin 3, ∀ σ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (dnSphereMat R i j) σ x = 0 :=
    fun i j σ => hbil_pd0 _ _ σ (contDiffOn_sphereProjVec 1 i) (contDiffOn_sphereProjVec 1 j)
  have hdT0 : ∀ σ : Fin 4, partialDerivWithin SelfSimilarDoubleCone (dnTrG R) σ x = 0 := by
    intro σ; unfold dnTrG
    rw [partialDerivWithin_cone_fin3_sum_fn
      (fun k => (contDiffOn_dnSphereMat hR_pert.cn k k).of_le (by norm_num)) σ x hx_cone]
    exact Finset.sum_eq_zero fun k _ => hdSp0 k k σ
  have hdS0 : ∀ i : Fin 3, ∀ σ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (dnShift R i) σ x = 0 := by
    intro i σ
    have hr : dnShift R i = fun z => (-1 : ℝ) * bilinearEval (R z) (outgoingNullGen z) (sphereProjVec i z) := by
      funext z; unfold dnShift; ring
    rw [hr, partialDerivWithin_cone_const_mul_fn (-1 : ℝ)
      (contDiffOn_bilinearEval hR1 (contDiffOn_outgoingNullGen 1) (contDiffOn_sphereProjVec 1 i))
      σ x hx_cone,
      hbil_pd0 _ _ σ (contDiffOn_outgoingNullGen 1) (contDiffOn_sphereProjVec 1 i), mul_zero]
  have hdG0 : ∀ i j : Fin 3, ∀ σ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (dnGamma R i j) σ x = 0 := by
    intro i j σ; unfold dnGamma
    rw [partialDerivWithin_cone_sub_fn
      ((contDiffOn_dnSphereMat hR_pert.cn i j).of_le (by norm_num))
      ((contDiffOn_const.mul ((contDiffOn_dnTrG hR_pert.cn).of_le (by norm_num))).mul
        (contDiffOn_sphereProjVec 1 i j.succ)) σ x hx_cone,
      partialDerivWithin_cone_mul_fn
        (contDiffOn_const.mul ((contDiffOn_dnTrG hR_pert.cn).of_le (by norm_num)))
        (contDiffOn_sphereProjVec 1 i j.succ) σ x hx_cone,
      partialDerivWithin_cone_const_mul_fn (1 / 2 : ℝ)
        ((contDiffOn_dnTrG hR_pert.cn).of_le (by norm_num)) σ x hx_cone,
      hdSp0 i j σ, hdT0 σ, hT0]
    ring
  exact ⟨hA0, hQ0, hT0, hS0, hG0, hdA0, hdQ0, hdT0, hdS0, hdG0⟩

/-- Second-order (`1`-jet) incoming-cone vanishing of `dnPsiCurl R` and `dnPsiDiv R` for any
`C³` `v`-shift double-null vacuum metric `g` with incoming Fefferman–Graham quadrupole data. -/
theorem remainder_psi_1jet_eq_zero_on_incomingNullCone
    {g : Spacetime4 → MetricTensor4} (ε : ℝ)
    (hgC3 : ∀ μ ν : Fin 4, ContDiffOn ℝ 3 (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g) (hIn : HasIncomingFGQuadrupoleData g ε) :
    let R := fun z => g z - (minkowskiMetric + ε • fgVDNLinearWave z)
    ∀ x ∈ IncomingNullCone,
      dnPsiCurl R x = 0 ∧
      dnPsiDiv R x = 0 ∧
      (∀ σ : Fin 4, partialDerivWithin SelfSimilarDoubleCone (dnPsiCurl R) σ x = 0) ∧
      (∀ σ : Fin 4, partialDerivWithin SelfSimilarDoubleCone (dnPsiDiv R) σ x = 0) := by
  intro R x hx
  have hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => g y μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (hgC3 μ ν).of_le (by norm_num)
  have hR_pert3 := isVShiftDoubleNullLinearPerturbation_remainder (by norm_num : 1 ≤ 3) ε hgC3 hg
  have h1jet := remainder_frame_1jet_eq_zero_on_incomingNullCone ε hgC2 hg hIn
  have hCurl0 : ∀ z ∈ IncomingNullCone, dnPsiCurl R z = 0 := by
    intro z hz; unfold dnPsiCurl
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold so3DerivWithin
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [(h1jet z hz).2.2.2.2.2.2.2.2.1 k α, mul_zero]
  have hDiv0 : ∀ z ∈ IncomingNullCone, dnPsiDiv R z = 0 := by
    intro z hz; unfold dnPsiDiv
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold sphereProjDerivWithin
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [(h1jet z hz).2.2.2.2.2.2.2.2.1 i α, mul_zero]
  have hx_cone := incomingNullCone_subset_selfSimilarDoubleCone hx
  have hdt_Curl0 : dtWithin (dnPsiCurl R) x = 0 := by
    unfold dnPsiCurl dtWithin
    rw [partialDerivWithin_cone_fin3_sum_fn
      (fun k => contDiffOn_so3DerivWithin (n := 1) k
        ((contDiffOn_dnShift hR_pert3.cn k).of_le (by norm_num))) 0 x hx_cone]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← so3DerivWithin_comm_dt k
      ((contDiffOn_dnShift hR_pert3.cn k).of_le (by norm_num)) x hx_cone]
    exact so3DerivWithin_eq_zero_on_incomingNullCone k
      (contDiffOn_dtWithin (n := 1) ((contDiffOn_dnShift hR_pert3.cn k).of_le (by norm_num)))
      (fun z hz => (h1jet z hz).2.2.2.2.2.2.2.2.1 k 0) hx
  have hdt_Div0 : dtWithin (dnPsiDiv R) x = 0 := by
    unfold dnPsiDiv dtWithin
    rw [partialDerivWithin_cone_fin3_sum_fn
      (fun i => contDiffOn_sphereProjDerivWithin (n := 1) i
        ((contDiffOn_dnShift hR_pert3.cn i).of_le (by norm_num))) 0 x hx_cone]
    have hso3 : ∀ i k : Fin 3, so3DerivWithin k (dtWithin (dnShift R i)) x = 0 :=
      fun i k => so3DerivWithin_eq_zero_on_incomingNullCone k
        (contDiffOn_dtWithin (n := 1) ((contDiffOn_dnShift hR_pert3.cn i).of_le (by norm_num)))
        (fun z hz => (h1jet z hz).2.2.2.2.2.2.2.2.1 i 0) hx
    refine Finset.sum_eq_zero fun i _ => ?_
    change dtWithin (sphereProjDerivWithin i (dnShift R i)) x = 0
    rw [← sphereProjDerivWithin_comm_dt i
      ((contDiffOn_dnShift hR_pert3.cn i).of_le (by norm_num)) x hx_cone]
    rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i (dtWithin (dnShift R i)) hx.1]
    fin_cases i <;> simp [hso3]
  refine ⟨hCurl0 x hx, hDiv0 x hx, fun σ => ?_, fun σ => ?_⟩
  · rw [(partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
      ((contDiffOn_dnPsiCurl (n := 2) hR_pert3.cn).of_le (by norm_num)) hCurl0 hx).2.2.2 σ,
      hdt_Curl0, mul_zero]
  · rw [(partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
      ((contDiffOn_dnPsiDiv (n := 2) hR_pert3.cn).of_le (by norm_num)) hDiv0 hx).2.2.2 σ,
      hdt_Div0, mul_zero]

end

end TruthMines.SelfSimilarVacuumTwist
