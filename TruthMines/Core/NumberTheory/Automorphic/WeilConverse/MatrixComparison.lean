module

public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.EllipticRigidity

/-! # The two-prime matrix comparison in Weil's converse theorem -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse

/-- The standard real translation as an actual determinant-one matrix. -/
def translation (x : ℝ) : SL(2, ℝ) :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The matrix with two positive diagonal entries used in the sign comparison.
Later the lower-left entry is a multiple of the level. -/
def pairMatrix (p q u c : ℝ) (h : p * q - u * c = 1) : SL(2, ℝ) :=
  ⟨!![p, -u; -c, q], by simpa [Matrix.det_fin_two_of] using h⟩

/-- Opposite off-diagonal signs preserve the determinant. -/
def oppositePair (p q u c : ℝ) (h : p * q - u * c = 1) : SL(2, ℝ) :=
  ⟨!![p, u; c, q], by simpa [Matrix.det_fin_two_of] using h⟩

/-- The stabilizer obtained by eliminating the same signed discrepancy twice. -/
def comparisonMatrix (p q u c : ℝ) (h : p * q - u * c = 1) : SL(2, ℝ) :=
  translation (2 * u / p) * (oppositePair p q u c h)⁻¹ *
    translation (2 * u / q) * pairMatrix p q u c h

theorem comparison_trace {p q u c : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p * q - u * c = 1) :
    (comparisonMatrix p q u c h).val.trace = 4 / (p * q) - 2 := by
  rw [comparisonMatrix, Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  change ((!![1, 2 * u / p; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![q, -u; -c, p] *
      !![1, 2 * u / q; 0, 1] * !![p, -u; -c, q]).trace = _
  simp [Matrix.trace_fin_two]
  field_simp [hp, hq]
  linear_combination (2 * p * q - 4 * u * c + 4) * h

private theorem trace_bounds {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (-2 : ℚ) < 4 / ((p : ℚ) * q) - 2 ∧ 4 / ((p : ℚ) * q) - 2 < -1 := by
  have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast hq
  have hpq : (4 : ℚ) < p * (q : ℚ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')]
  have hpos : 0 < (p : ℚ) * q := by linarith
  constructor
  · linarith [div_pos (by norm_num : (0 : ℚ) < 4) hpos]
  · have h := (div_lt_iff₀ hpos).mpr (show 4 < 1 * ((p : ℚ) * q) by simpa using hpq)
    linarith

/-- A positive-weight discrepancy stabilized by the explicit two-prime comparison matrix
vanishes. Primality is needed for the Fourier identities, not this coercion/trace step. -/
theorem zero_of_comparison_invariance {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    {u c : ℝ} (hd : (p : ℝ) * q - u * c = 1) {k : ℕ} (hk : 0 < k)
    {E : ℍ → ℂ} (hE : MDiff E)
    (hinv : E ∣[(k : ℤ)] (comparisonMatrix p q u c hd).toGL = E) : E = 0 := by
  let A := comparisonMatrix p q u c hd
  let r : ℚ := 4 / ((p : ℚ) * q) - 2
  have htr : A.val.trace = (r : ℝ) := by
    dsimp [A, r]
    push_cast
    exact comparison_trace (by exact_mod_cast (by omega : p ≠ 0))
      (by exact_mod_cast (by omega : q ≠ 0)) hd
  obtain ⟨hl, hu⟩ := trace_bounds hp hq
  have hrreal : (-2 : ℝ) < (r : ℝ) ∧ (r : ℝ) < -1 := by
    have h' : (-2 : ℚ) < r ∧ r < -1 := ⟨hl, hu⟩
    exact_mod_cast h'
  have hnot (n : ℤ) : (n : ℚ) ≠ r := by
    intro hn
    have lower : (-2 : ℤ) < n := by exact_mod_cast (hn ▸ hl : (-2 : ℚ) < (n : ℚ))
    have upper : n < (-1 : ℤ) := by exact_mod_cast (hn ▸ hu : (n : ℚ) < -1)
    omega
  have hEll : A.toGL.IsElliptic := by
    change A.val.discr < 0
    rw [Matrix.discr_fin_two, A.property, htr]
    nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < (r : ℝ) + 2)
      (by linarith : (r : ℝ) - 2 < 0)]
  exact weil_elliptic_lemma A.property hEll r htr hnot hk hE hinv

/-- Addition of real translations, as actual matrices rather than formal operators. -/
theorem translation_mul (x y : ℝ) : translation x * translation y = translation (x + y) := by
  apply Subtype.ext
  change (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, y; 0, 1] = !![1, x + y; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

theorem translation_zero : translation 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [translation, Matrix.one_apply]

theorem translation_neg (x : ℝ) : translation (-x) = (translation x)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [translation_mul, neg_add_cancel, translation_zero]

/-- Cancel the two signed translation discrepancies in the slash action itself.
No vanishing of a principal Fourier component is assumed. -/
private theorem signed_action {k : ℤ} {E E' : ℍ → ℂ}
    (x y A B : GL (Fin 2) ℝ)
    (h₁ : E ∣[k] x = E' ∣[k] x⁻¹)
    (h₂ : E ∣[k] (A⁻¹ * y⁻¹) = E' ∣[k] (B⁻¹ * y)) :
    E ∣[k] (x * x * B⁻¹ * (y * y) * A) = E := by
  have h₁' := congrArg (fun F : ℍ → ℂ => F ∣[k] x) h₁
  have hx : E ∣[k] (x * x) = E' := by simpa [← SlashAction.slash_mul] using h₁'
  have h₂' := congrArg (fun F : ℍ → ℂ => F ∣[k] (y * A)) h₂
  rw [← hx] at h₂'
  simpa [← SlashAction.slash_mul, mul_assoc] using h₂'.symm

/-- Weil's two signed prime relations already force the discrepancy to vanish;
the trace and the positive-weight analytic lemma are conclusions, not input data. -/
theorem zero_of_two_signed_relations {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    {u c : ℝ} (hd : (p : ℝ) * q - u * c = 1) {k : ℕ} (hk : 0 < k)
    {E E' : ℍ → ℂ} (hE : MDiff E)
    (h₁ : E ∣[(k : ℤ)] (translation (u / p)).toGL =
      E' ∣[(k : ℤ)] (translation (-(u / p))).toGL)
    (h₂ : E ∣[(k : ℤ)] (((pairMatrix p q u c hd)⁻¹ * translation (-(u / q))).toGL) =
      E' ∣[(k : ℤ)] (((oppositePair p q u c hd)⁻¹ * translation (u / q)).toGL)) : E = 0 := by
  apply zero_of_comparison_invariance hp hq hd hk hE
  rw [translation_neg, map_inv] at h₁
  simp only [translation_neg, map_mul, map_inv] at h₂
  have hh := signed_action _ _ _ _ h₁ h₂
  have hp' : translation (2 * u / p) = translation (u / p) * translation (u / p) := by
    rw [translation_mul]; congr 1; ring
  have hq' : translation (2 * u / q) = translation (u / q) * translation (u / q) := by
    rw [translation_mul]; congr 1; ring
  simpa only [comparisonMatrix, hp', hq', map_mul, map_inv] using hh

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
