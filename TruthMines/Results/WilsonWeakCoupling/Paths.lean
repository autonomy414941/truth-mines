module

public import TruthMines.Results.WilsonWeakCoupling.Chain

/-!
# Lower bounds by integration over paths through a common box
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] (W : Weight X)

namespace Weight

omit [T2Space X] [SecondCountableTopology X] in
theorem mass_on {g : C(X, ℝ)} {c b : ℝ} {s : Set X}
    (hg : ∀ x, 0 ≤ g x) (hs : MeasurableSet s) (hb : b ≤ μ.real s)
    (hc : 0 ≤ c) (hl : ∀ y ∈ s, c ≤ g y) : b * c ≤ mass μ g := by
  have h := intC μ g.continuous
  have hi := setIntegral_mono_on (integrable_const c).integrableOn h.integrableOn hs hl
  rw [setIntegral_const, smul_eq_mul] at hi
  exact (mul_le_mul_of_nonneg_right hb hc).trans
    (hi.trans (setIntegral_le_integral h (.of_forall hg)))

private def row (x : X) : C(X, ℝ) := ⟨W.K x, W.continuous_right x⟩

private theorem iterate_apply (p : ℕ) (x : X) (g : C(X, ℝ)) :
    (W.step μ ^ (p+1)) g x = mass μ ((W.step μ ^ p) (W.row x) * g) := by
  rw [pow_succ', Module.End.mul_apply, ← W.paired_pow μ]
  rfl

private theorem iterate_sym (p : ℕ) (x y : X) :
    (W.step μ ^ p) (W.row x) y = (W.step μ ^ p) (W.row y) x := by
  cases p with
  | zero => exact W.sym x y
  | succ p =>
    rw [W.iterate_apply μ, W.iterate_apply μ, ← W.paired_pow μ, mul_comm]

variable (D : X → Set X) (b k k₀ : ℝ)

private theorem lower_along
    (hD : ∀ x, MeasurableSet (D x)) (hb : ∀ x, b ≤ μ.real (D x))
    (hb' : 0 ≤ b) (hk : 0 ≤ k) (hk₀ : 0 ≤ k₀) (p : ℕ) (x₀ : X) (u : ℕ → X)
    (h0 : ∀ y ∈ D (u 0), k₀ ≤ W.K x₀ y)
    (hu : ∀ i < p, ∀ y ∈ D (u i), ∀ z ∈ D (u (i+1)), k ≤ W.K z y)
    (z : X) (hz : z ∈ D (u p)) :
    k₀ * (b*k)^p ≤ (W.step μ ^ p) (W.row x₀) z := by
  induction p generalizing z with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    exact h0 z hz
  | succ p ih =>
    rw [pow_succ' (W.step μ), Module.End.mul_apply]
    let f := (W.step μ ^ p) (W.row x₀)
    have hf y : 0 ≤ f y := W.step_pow_nonneg μ (f := W.row x₀)
      (fun x => (W.pos x₀ x).le) p y
    calc
      _ = b * (k * (k₀ * (b*k)^p)) := by rw [pow_succ]; ring
      _ ≤ mass μ (W.row z * f) := by
        refine mass_on μ (fun x => mul_nonneg (W.pos z x).le (hf x)) (hD (u p))
          (hb (u p)) (by positivity) ?_
        intro y hy
        exact mul_le_mul (hu p (Nat.lt_succ_self _) y hy z hz)
          (ih (fun i hi => hu i (Nat.lt_succ_of_lt hi)) y hy) (by positivity) (W.pos z y).le
      _ = _ := rfl

/-- Only one common destination is needed. Intermediate locations
may depend arbitrarily on the starting point, with no measurability
assumption on the choice of paths. -/
theorem lower_via_paths
    (hD : ∀ x, MeasurableSet (D x)) (hb : ∀ x, b ≤ μ.real (D x))
    (hb' : 0 ≤ b) (hk : 0 ≤ k) (hk₀ : 0 ≤ k₀) (p : ℕ) (o : X)
    (A : C(X, ℝ)) (ha : ∀ x, 0 ≤ A x) (hm : ∀ x, A x ≤ 1)
    (hpath : ∀ x, 0 < A x → ∃ u : ℕ → X, u p = o ∧
      (∀ y ∈ D (u 0), k₀ ≤ W.K x y) ∧
      (∀ i < p, ∀ y ∈ D (u i), ∀ z ∈ D (u (i+1)), k ≤ W.K z y))
    (g : C(X, ℝ)) (hg : ∀ x, 0 ≤ g x) (x : X) :
    (b * (k₀ * (b*k)^p)^2) * A x * mass μ (A * g) ≤
      (W.step μ ^ ((p+1)+(p+1))) g x := by
  let a := k₀ * (b*k)^p
  have ha' : 0 ≤ a := by unfold a; positivity
  have hl (y : X) (z : X) (hz : z ∈ D o) :
      a * A y ≤ (W.step μ ^ p) (W.row y) z := by
    rcases (ha y).eq_or_lt with h|h
    · rw [← h, mul_zero]
      exact W.step_pow_nonneg μ (f := W.row y) (fun t => (W.pos y t).le) p z
    · obtain ⟨u, ho, hstart, hu⟩ := hpath y h
      exact (mul_le_of_le_one_right ha' (hm _)).trans
        (W.lower_along μ D b k k₀ hD hb hb' hk hk₀ p y u hstart hu z (ho.symm ▸ hz))
  have hi (z : X) (hz : z ∈ D o) :
      a * mass μ (A * g) ≤ (W.step μ ^ (p+1)) g z := by
    rw [W.iterate_apply μ, ← smul_eq_mul a, ← map_smul]
    refine mass_mono μ fun y => ?_
    change a * (A y * g y) ≤ (W.step μ ^ p) (W.row z) y * g y
    rw [← mul_assoc, W.iterate_sym μ p z]
    exact mul_le_mul_of_nonneg_right (hl y z hz) (hg y)
  have hm' : 0 ≤ mass μ (A * g) := integral_nonneg fun y => mul_nonneg (ha y) (hg y)
  rw [pow_add, Module.End.mul_apply, W.iterate_apply μ]
  calc
    _ = b * ((a * A x) * (a * mass μ (A * g))) := by unfold a; ring
    _ ≤ _ := by
      refine mass_on μ (fun y => mul_nonneg
        (W.step_pow_nonneg μ (f := W.row x) (fun t => (W.pos x t).le) p y)
        (W.step_pow_nonneg μ hg (p+1) y)) (hD o) (hb o)
        (mul_nonneg (mul_nonneg ha' (ha x)) (mul_nonneg ha' hm')) ?_
      intro y hy
      exact mul_le_mul (hl x y hy) (hi y hy) (mul_nonneg ha' hm')
        (W.step_pow_nonneg μ (f := W.row x) (fun t => (W.pos x t).le) p y)

/-- Test the positive eigenfunction at its minimum in one distinguished box. -/
theorem eigen_ge_box {Ω : C(X, ℝ)} {v : ℝ} (hΩ : ∀ x, 0 < Ω x)
    (he : W.step μ Ω = v • Ω) {s : Set X}
    (hs : IsCompact s) (hne : s.Nonempty) {b k : ℝ} (hb : b ≤ μ.real s)
    (hk : 0 ≤ k) (hl : ∀ y ∈ s, ∀ z ∈ s, k ≤ W.K y z) : b * k ≤ v := by
  obtain ⟨z,hz,hmin⟩ := hs.exists_isMinOn hne Ω.continuous.continuousOn
  apply le_of_mul_le_mul_right _ (hΩ z)
  have hz' : W.step μ Ω z = v * Ω z := congrArg (fun f : C(X, ℝ) => f z) he
  rw [← hz', mul_assoc]
  change b * (k * Ω z) ≤ mass μ (W.row z * Ω)
  exact mass_on μ (fun y => mul_nonneg (W.pos z y).le (hΩ y).le)
    hs.measurableSet hb (mul_nonneg hk (hΩ z).le) fun y hy =>
      mul_le_mul (hl z hz y hy) (hmin hy) (hΩ z).le (W.pos z y).le

end Weight

end TruthMines.WilsonWeakCoupling
