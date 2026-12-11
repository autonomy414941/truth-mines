import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Furstenberg's `×2, ×3` Invariant Measure Conjecture on `ℝ / ℤ`

Hillel Furstenberg (*Math. Systems Theory* 1 (1967), 1–49) proved that the only infinite closed
subsets of the unit circle `𝕋 = ℝ / ℤ` simultaneously invariant under `×2` and `×3` is `𝕋` itself
(Theorem IV.1), and posed the measure-theoretic **Furstenberg `×2, ×3` Conjecture**:

> Every atomless Borel probability measure `μ` on `𝕋 = ℝ / ℤ` (`AddCircle (1 : ℝ)`) that is jointly
> invariant and ergodic under `x ↦ 2x` and `x ↦ 3x` equals normalized Haar/Lebesgue measure.

More generally, for any **multiplicatively independent** integers `p, q ≥ 2` (`p^a = q^b` only for
`a = b = 0`), **Furstenberg's `×p, ×q` Conjecture** asserts that normalized Haar measure is the
unique atomless jointly `(×p, ×q)`-ergodic Borel probability measure on `AddCircle (1 : ℝ)`. Daniel
Rudolph (*Invent. Math.* 99 (1990), 455–487) and Aimee S. A. Johnson (*Israel J. Math.* 80 (1992),
285–310) proved the conjecture under positive Kolmogorov–Sinai entropy, leaving the zero-entropy
singular non-Rajchman regime as the open core.

This foundational module sets up:
1. Circle multiplication endomorphisms `circleMulMap m : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)`,
   their semigroup action, and Fourier monomial pullback `fourier k (circleMulMap m x) = fourier (m * k) x`.
2. Measure invariance `IsTimesInvariant m μ`, joint `(×p, ×q)`-ergodicity `IsJointlyTimesErgodic p q μ`
   (aligned with Mathlib's `Ergodic` / `MeasurePreserving` / `NullMeasurableSet` API), and
   `MultiplicativelyIndependent p q`.
3. Exact pure-kernel formulations of `FurstenbergTimesTwoTimesThreeConjecture` and
   `FurstenbergTimesPTimesQConjecture`, atomlessness (`NullSingletonClass`) of `haarAddCircle`,
   `MultiplicativelyIndependent 2 3` (contrasted with `¬ MultiplicativelyIndependent 2 4`), and the
   atomic Dirac witness certifying that `NullSingletonClass μ` cannot be omitted.
-/

set_option autoImplicit false

namespace TruthMines.FurstenbergTimesTwoTimesThree

open MeasureTheory MeasureTheory.Measure Filter Set

noncomputable instance instFactZeroLtOneReal : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- Multiplication-by-`m` endomorphism `x ↦ m • x` on the unit additive circle `AddCircle (1 : ℝ)`. -/
def circleMulMap (m : ℕ) (x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  m • x

@[simp]
theorem circleMulMap_zero (x : AddCircle (1 : ℝ)) : circleMulMap 0 x = 0 :=
  zero_nsmul x

@[simp]
theorem circleMulMap_one (x : AddCircle (1 : ℝ)) : circleMulMap 1 x = x :=
  one_nsmul x

@[simp]
theorem circleMulMap_map_zero (m : ℕ) : circleMulMap m 0 = 0 :=
  nsmul_zero m

theorem circleMulMap_add (m : ℕ) (x y : AddCircle (1 : ℝ)) :
    circleMulMap m (x + y) = circleMulMap m x + circleMulMap m y :=
  nsmul_add x y m

theorem circleMulMap_mul (m₁ m₂ : ℕ) :
    circleMulMap (m₁ * m₂) = circleMulMap m₁ ∘ circleMulMap m₂ := by
  ext x
  simp only [circleMulMap, Function.comp_apply]
  rw [mul_comm, mul_nsmul]

theorem continuous_circleMulMap (m : ℕ) : Continuous (circleMulMap m) :=
  continuous_nsmul m

@[fun_prop]
theorem measurable_circleMulMap (m : ℕ) : Measurable (circleMulMap m) :=
  (continuous_circleMulMap m).measurable

/-- Pulling back the `k`-th Fourier character along `circleMulMap m` shifts the frequency to `m * k`. -/
theorem fourier_comp_circleMulMap (m : ℕ) (k : ℤ) (x : AddCircle (1 : ℝ)) :
    fourier k (circleMulMap m x) = fourier ((m : ℤ) * k) x := by
  simp only [fourier_apply, circleMulMap]
  congr 1
  rw [← natCast_zsmul, smul_smul, mul_comm]

/-- A Borel measure `μ` on `AddCircle (1 : ℝ)` is `×m`-invariant (`(T_m)_* μ = μ`). -/
def IsTimesInvariant (m : ℕ) (μ : Measure (AddCircle (1 : ℝ))) : Prop :=
  Measure.map (circleMulMap m) μ = μ

theorem isTimesInvariant_one (μ : Measure (AddCircle (1 : ℝ))) : IsTimesInvariant 1 μ := by
  unfold IsTimesInvariant
  have h_id : circleMulMap 1 = id := by ext x; exact circleMulMap_one x
  rw [h_id, Measure.map_id]

theorem IsTimesInvariant.measurePreserving {m : ℕ} {μ : Measure (AddCircle (1 : ℝ))}
    (h : IsTimesInvariant m μ) : MeasurePreserving (circleMulMap m) μ μ :=
  ⟨measurable_circleMulMap m, h⟩

theorem IsTimesInvariant.mul {m₁ m₂ : ℕ} {μ : Measure (AddCircle (1 : ℝ))}
    (h₁ : IsTimesInvariant m₁ μ) (h₂ : IsTimesInvariant m₂ μ) :
    IsTimesInvariant (m₁ * m₂) μ := by
  unfold IsTimesInvariant at *
  rw [circleMulMap_mul, ← Measure.map_map (measurable_circleMulMap m₁) (measurable_circleMulMap m₂),
    h₂, h₁]

theorem IsTimesInvariant.pow {m : ℕ} {μ : Measure (AddCircle (1 : ℝ))}
    (h : IsTimesInvariant m μ) : ∀ a : ℕ, IsTimesInvariant (m ^ a) μ
  | 0 => by simpa using isTimesInvariant_one μ
  | a + 1 => by
      rw [pow_succ]
      exact (h.pow a).mul h

theorem IsTimesInvariant.pow_mul_pow {p q : ℕ} {μ : Measure (AddCircle (1 : ℝ))}
    (hp : IsTimesInvariant p μ) (hq : IsTimesInvariant q μ) (a b : ℕ) :
    IsTimesInvariant (p ^ a * q ^ b) μ :=
  (hp.pow a).mul (hq.pow b)

/-- Joint `(×p, ×q)`-ergodicity of a measure `μ` on `AddCircle (1 : ℝ)`: `μ` is invariant under
both `circleMulMap p` and `circleMulMap q`, and every `μ`-null-measurable set `s` that is almost
invariant under both `circleMulMap p` and `circleMulMap q` is either almost empty or almost full. -/
structure IsJointlyTimesErgodic (p q : ℕ) (μ : Measure (AddCircle (1 : ℝ))) : Prop where
  invariant_left : IsTimesInvariant p μ
  invariant_right : IsTimesInvariant q μ
  aeconst_set ⦃s : Set (AddCircle (1 : ℝ))⦄ :
    NullMeasurableSet s μ →
    (circleMulMap p ⁻¹' s : Set (AddCircle (1 : ℝ))) =ᵐ[μ] s →
    (circleMulMap q ⁻¹' s : Set (AddCircle (1 : ℝ))) =ᵐ[μ] s →
    EventuallyEmptyOrUniv s (ae μ)

/-- Two integers `p, q ≥ 2` are **multiplicatively independent** if `p^a = q^b` holds in `ℕ`
only for `a = 0` and `b = 0` (equivalently, `log p / log q ∉ ℚ`). -/
def MultiplicativelyIndependent (p q : ℕ) : Prop :=
  2 ≤ p ∧ 2 ≤ q ∧ ∀ a b : ℕ, p ^ a = q ^ b → a = 0 ∧ b = 0

theorem multiplicativelyIndependent_of_prime_ne {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    MultiplicativelyIndependent p q := by
  refine ⟨hp.two_le, hq.two_le, fun a b hab => ?_⟩
  have ha : a = 0 := by
    have h1 := congrArg (fun n => n.factorization p) hab
    simpa [Nat.Prime.factorization_pow, hp, hq, hne.symm] using h1
  subst ha
  have hb : b = 0 := by
    have h2 : q ^ b = 1 := by simpa using hab.symm
    have hq2 := hq.two_le
    rcases (Nat.pow_eq_one.mp h2) with hq1 | hb0
    · omega
    · exact hb0
  exact ⟨rfl, hb⟩

/-- `2` and `3` are multiplicatively independent. -/
theorem multiplicativelyIndependent_two_three : MultiplicativelyIndependent 2 3 :=
  multiplicativelyIndependent_of_prime_ne Nat.prime_two Nat.prime_three (by decide)

/-- `2` and `4` are multiplicatively dependent (`2^2 = 4^1`). -/
theorem not_multiplicativelyIndependent_two_four : ¬ MultiplicativelyIndependent 2 4 := by
  intro h
  have h21 := h.2.2 2 1 (by norm_num)
  omega

/-- Normalized Haar measure `AddCircle.haarAddCircle` on `AddCircle (1 : ℝ)` is atomless
(`NullSingletonClass`). -/
instance nullSingletonClass_haarAddCircle :
    NullSingletonClass (AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  constructor
  intro x
  have hvol_eq : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [← hvol_eq]
  have hsub : ({x} : Set (AddCircle (1 : ℝ))) ⊆ Metric.closedBall x 0 := by
    intro y hy
    rcases mem_singleton_iff.mp hy with rfl
    exact Metric.mem_closedBall_self le_rfl
  refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ?_)
  rw [AddCircle.volume_closedBall]
  simp

/-- **Furstenberg's `×2, ×3` Invariant Measure Conjecture** (Furstenberg 1967):
Every atomless Borel probability measure on `AddCircle (1 : ℝ)` that is jointly invariant and
ergodic under `×2` and `×3` equals normalized Haar measure `AddCircle.haarAddCircle`. -/
def FurstenbergTimesTwoTimesThreeConjecture : Prop :=
  ∀ (μ : Measure (AddCircle (1 : ℝ))),
    IsProbabilityMeasure μ →
    NullSingletonClass μ →
    IsJointlyTimesErgodic 2 3 μ →
    μ = AddCircle.haarAddCircle

/-- **Furstenberg's `×p, ×q` Invariant Measure Conjecture** (general multiplicatively independent
form): For all multiplicatively independent `p, q ≥ 2`, every atomless jointly `(×p, ×q)`-ergodic
Borel probability measure on `AddCircle (1 : ℝ)` equals `AddCircle.haarAddCircle`. -/
def FurstenbergTimesPTimesQConjecture : Prop :=
  ∀ (p q : ℕ), MultiplicativelyIndependent p q →
    ∀ (μ : Measure (AddCircle (1 : ℝ))),
      IsProbabilityMeasure μ →
      NullSingletonClass μ →
      IsJointlyTimesErgodic p q μ →
      μ = AddCircle.haarAddCircle

/-- `FurstenbergTimesPTimesQConjecture` specializes to `FurstenbergTimesTwoTimesThreeConjecture`
via `multiplicativelyIndependent_two_three`. -/
theorem FurstenbergTimesPTimesQConjecture.implies_two_three
    (h : FurstenbergTimesPTimesQConjecture) :
    FurstenbergTimesTwoTimesThreeConjecture :=
  fun μ hprob hatom herg => h 2 3 multiplicativelyIndependent_two_three μ hprob hatom herg

/-! ### Sharpness of the Atomlessness (`NullSingletonClass`) Hypothesis -/

/-- The Dirac probability measure `δ_0` at `0 ∈ AddCircle (1 : ℝ)` is jointly `(×p, ×q)`-ergodic
for all `p, q : ℕ`. -/
theorem dirac_zero_isJointlyTimesErgodic (p q : ℕ) :
    IsJointlyTimesErgodic p q (Measure.dirac (0 : AddCircle (1 : ℝ))) where
  invariant_left := by
    unfold IsTimesInvariant
    ext s hs
    rw [Measure.map_apply (measurable_circleMulMap p) hs,
      Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ ((measurable_circleMulMap p) hs)]
    by_cases h0 : (0 : AddCircle (1 : ℝ)) ∈ s
    · have h0' : (0 : AddCircle (1 : ℝ)) ∈ circleMulMap p ⁻¹' s := by
        simpa [circleMulMap_map_zero] using h0
      rw [Set.indicator_of_mem h0', Set.indicator_of_mem h0]
    · have h0' : (0 : AddCircle (1 : ℝ)) ∉ circleMulMap p ⁻¹' s := by
        simpa [circleMulMap_map_zero] using h0
      rw [Set.indicator_of_notMem h0', Set.indicator_of_notMem h0]
  invariant_right := by
    unfold IsTimesInvariant
    ext s hs
    rw [Measure.map_apply (measurable_circleMulMap q) hs,
      Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ ((measurable_circleMulMap q) hs)]
    by_cases h0 : (0 : AddCircle (1 : ℝ)) ∈ s
    · have h0' : (0 : AddCircle (1 : ℝ)) ∈ circleMulMap q ⁻¹' s := by
        simpa [circleMulMap_map_zero] using h0
      rw [Set.indicator_of_mem h0', Set.indicator_of_mem h0]
    · have h0' : (0 : AddCircle (1 : ℝ)) ∉ circleMulMap q ⁻¹' s := by
        simpa [circleMulMap_map_zero] using h0
      rw [Set.indicator_of_notMem h0', Set.indicator_of_notMem h0]
  aeconst_set := by
    intro s _ _ _
    rw [Filter.eventuallyEmptyOrUniv_iff]
    have hcompl0 : (Measure.dirac (0 : AddCircle (1 : ℝ))) ({(0 : AddCircle (1 : ℝ))}ᶜ) = 0 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton 0).compl]
      exact Set.indicator_of_notMem (by simp) _
    by_cases h0 : (0 : AddCircle (1 : ℝ)) ∈ s
    · left
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) hcompl0
      intro hx0
      rcases Set.mem_singleton_iff.mp hx0 with rfl
      exact hx h0
    · right
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) hcompl0
      intro hx0
      rcases Set.mem_singleton_iff.mp hx0 with rfl
      exact h0 (not_not.mp hx)

/-- `Measure.dirac 0` is distinct from `AddCircle.haarAddCircle`. -/
theorem dirac_zero_ne_haarAddCircle :
    Measure.dirac (0 : AddCircle (1 : ℝ)) ≠ AddCircle.haarAddCircle := by
  intro h
  have h1 : (Measure.dirac (0 : AddCircle (1 : ℝ))) {(0 : AddCircle (1 : ℝ))} =
      (AddCircle.haarAddCircle (T := (1 : ℝ))) {(0 : AddCircle (1 : ℝ))} :=
    congrArg (fun ν : Measure (AddCircle (1 : ℝ)) => ν {(0 : AddCircle (1 : ℝ))}) h
  simp [measure_singleton] at h1

/-- Without `NullSingletonClass μ`, the conclusion of `FurstenbergTimesTwoTimesThreeConjecture`
is false (`δ_0` is a jointly `(×2, ×3)`-ergodic probability measure distinct from Haar measure). -/
theorem not_furstenberg_without_nullSingletonClass :
    ¬ (∀ (μ : Measure (AddCircle (1 : ℝ))),
        IsProbabilityMeasure μ →
        IsJointlyTimesErgodic 2 3 μ →
        μ = AddCircle.haarAddCircle) := by
  intro h
  exact dirac_zero_ne_haarAddCircle (h (Measure.dirac 0) inferInstance (dirac_zero_isJointlyTimesErgodic 2 3))

end TruthMines.FurstenbergTimesTwoTimesThree
