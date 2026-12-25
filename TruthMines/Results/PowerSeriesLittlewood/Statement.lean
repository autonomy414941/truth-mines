module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Statements for Adamczewski–Bugeaud (2007) Power-Series Question 2 over Infinite Fields

Defines the Laurent-series degree valuation `laurentNorm`, polynomial embedding `polyToLaurent`,
polynomial distance `distToPoly`, badly approximable series `IsBadlyApproxSeries`, polynomial
linear independence `ArePolyLinearlyIndependent`, Littlewood and quadratic Littlewood properties,
`PGL₂(k(X))` rational homography equivalence `ArePolyHomographic` / `polyHomographySetoid`, and
the two headline claims.
-/

@[expose] public section

noncomputable section

open scoped Classical Polynomial

namespace TruthMines.Results.PowerSeriesLittlewood

variable {k : Type*} [Field k]

/-- The uniformizer `X = T⁻¹` inside `k((T)) = k((X⁻¹))`. -/
def invUniformizer (k : Type*) [Field k] : LaurentSeries k :=
  HahnSeries.single (-1 : ℤ) (1 : k)

/-- Canonical ring embedding `k[X] →+* k((X⁻¹))` sending `X ↦ T⁻¹`. -/
def polyToLaurent : Polynomial k →+* LaurentSeries k :=
  Polynomial.eval₂RingHom HahnSeries.C (invUniformizer k)

lemma invUniformizer_pow (m : ℕ) :
    (invUniformizer k) ^ m = HahnSeries.single (-(m : ℤ)) (1 : k) := by
  induction m with
  | zero =>
    simp [invUniformizer]
  | succ m ih =>
    rw [pow_succ, ih, invUniformizer, HahnSeries.single_mul_single]
    have hidx : -(m : ℤ) + (-1 : ℤ) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, mul_one]

lemma polyToLaurent_monomial (m : ℕ) (a : k) :
    polyToLaurent (Polynomial.monomial m a) = HahnSeries.single (-(m : ℤ)) a := by
  change Polynomial.eval₂ HahnSeries.C (invUniformizer k) (Polynomial.monomial m a) = _
  rw [Polynomial.eval₂_monomial, invUniformizer_pow, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

lemma coeff_polyToLaurent (P : Polynomial k) (n : ℤ) :
    (polyToLaurent P).coeff n = if n ≤ 0 then P.coeff (-n).toNat else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, HahnSeries.coeff_add, hp, hq, Polynomial.coeff_add]
    split_ifs <;> ring
  | monomial m a =>
    rw [polyToLaurent_monomial]
    by_cases hn : n = -(m : ℤ)
    · subst hn
      have hle : -(m : ℤ) ≤ 0 := by omega
      simp [hle]
    · simp only [HahnSeries.coeff_single_of_ne hn]
      split_ifs with hle
      · have hne : (-n).toNat ≠ m := by omega
        symm
        exact Polynomial.coeff_monomial_of_ne a hne
      · rfl

lemma polyToLaurent_injective : Function.Injective (polyToLaurent (k := k)) := by
  intro P Q hPQ
  ext m
  have h := congr_arg (fun F : LaurentSeries k => F.coeff (-(m : ℤ))) hPQ
  simpa [coeff_polyToLaurent] using h

@[simp]
lemma polyToLaurent_eq_zero_iff (P : Polynomial k) :
    polyToLaurent P = 0 ↔ P = 0 :=
  ⟨fun h => polyToLaurent_injective (by simpa using h), fun h => by simp [h]⟩

/-- The degree valuation `|F| = 2^(deg F) = 2^(-order F)` on `k((X⁻¹))`, with `|0| = 0`. -/
def laurentNorm (F : LaurentSeries k) : ℝ :=
  if F = 0 then 0 else (2 : ℝ) ^ (-F.order)

/-- Distance to the nearest polynomial `‖F‖ = inf_{P ∈ k[X]} |F - P|`. -/
def distToPoly (F : LaurentSeries k) : ℝ :=
  ⨅ P : Polynomial k, laurentNorm (F - polyToLaurent P)

/-- The set `Bad` of badly approximable formal power series in `k((X⁻¹))`
(Adamczewski–Bugeaud 2007, §1): `inf_{q ∈ k[X] \ {0}} |q| · ‖q Θ‖ > 0`. -/
def IsBadlyApproxSeries (Θ : LaurentSeries k) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ q : Polynomial k, q ≠ 0 →
    c ≤ laurentNorm (polyToLaurent q) * distToPoly (polyToLaurent q * Θ)

/-- Linear independence of `1, Θ, Φ` over `k[X]`. -/
def ArePolyLinearlyIndependent (Θ Φ : LaurentSeries k) : Prop :=
  ∀ A B C : Polynomial k,
    polyToLaurent A * Θ + polyToLaurent B * Φ + polyToLaurent C = 0 →
      A = 0 ∧ B = 0 ∧ C = 0

/-- The function-field Littlewood conjecture property for a pair `(Θ, Φ)` in `k((X⁻¹))`:
`inf_{q ∈ k[X] \ {0}} |q| · ‖q Θ‖ · ‖q Φ‖ = 0`. -/
def SatisfiesLittlewoodSeries (Θ Φ : LaurentSeries k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : Polynomial k, q ≠ 0 ∧
    laurentNorm (polyToLaurent q) *
      distToPoly (polyToLaurent q * Θ) *
      distToPoly (polyToLaurent q * Φ) < ε

/-- The quadratic Littlewood property of Adamczewski–Bugeaud (2007) Question 2 (eq. 2.2):
`liminf_{deg q → +∞} |q|² · ‖q Θ‖ · ‖q Φ‖ < +∞`. -/
def QuadraticLittlewoodSeriesBounded (Θ Φ : LaurentSeries k) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, ∃ q : Polynomial k, q ≠ 0 ∧ D ≤ q.natDegree ∧
    (laurentNorm (polyToLaurent q)) ^ 2 *
      distToPoly (polyToLaurent q * Θ) *
      distToPoly (polyToLaurent q * Φ) ≤ C

/-- Rational homography (`PGL₂(k(X))`) equivalence over `k[X]`:
`Φ₂ = (A Φ₁ + B) / (C Φ₁ + D)` with `A D - B C ≠ 0`. -/
def ArePolyHomographic (Φ₁ Φ₂ : LaurentSeries k) : Prop :=
  ∃ A B C D : Polynomial k,
    A * D - B * C ≠ 0 ∧
    polyToLaurent C * Φ₁ + polyToLaurent D ≠ 0 ∧
    Φ₂ = (polyToLaurent A * Φ₁ + polyToLaurent B) /
         (polyToLaurent C * Φ₁ + polyToLaurent D)

lemma arePolyHomographic_refl (Φ : LaurentSeries k) : ArePolyHomographic Φ Φ := by
  refine ⟨1, 0, 0, 1, ?_, ?_, ?_⟩ <;> simp

private lemma field_mobius_inv_den {L : Type*} [Field L] {a b c d x : L}
    (hden : c * x + d ≠ 0) :
    -c * ((a * x + b) / (c * x + d)) + a = (a * d - b * c) / (c * x + d) := by
  rw [eq_div_iff hden, add_mul, ← mul_div_assoc, div_mul_cancel₀ _ hden]
  ring

private lemma field_mobius_inv_eq {L : Type*} [Field L] {a b c d x : L}
    (hden : c * x + d ≠ 0) (hdet : a * d - b * c ≠ 0) :
    x = (d * ((a * x + b) / (c * x + d)) + -b) / (-c * ((a * x + b) / (c * x + d)) + a) := by
  rw [field_mobius_inv_den hden]
  have hnum : d * ((a * x + b) / (c * x + d)) + -b = (x * (a * d - b * c)) / (c * x + d) := by
    rw [eq_div_iff hden, add_mul, ← mul_div_assoc, div_mul_cancel₀ _ hden]
    ring
  rw [hnum, div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ _ hdet]

private lemma field_mobius_comp_den {L : Type*} [Field L] {a₁ b₁ c₁ d₁ c₂ d₂ x : L}
    (hden₁ : c₁ * x + d₁ ≠ 0) :
    c₂ * ((a₁ * x + b₁) / (c₁ * x + d₁)) + d₂ =
      ((c₂ * a₁ + d₂ * c₁) * x + (c₂ * b₁ + d₂ * d₁)) / (c₁ * x + d₁) := by
  rw [eq_div_iff hden₁, add_mul, ← mul_div_assoc, div_mul_cancel₀ _ hden₁]
  ring

private lemma field_mobius_comp_eq {L : Type*} [Field L] {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ x : L}
    (hden₁ : c₁ * x + d₁ ≠ 0) :
    (a₂ * ((a₁ * x + b₁) / (c₁ * x + d₁)) + b₂) /
      (c₂ * ((a₁ * x + b₁) / (c₁ * x + d₁)) + d₂) =
    ((a₂ * a₁ + b₂ * c₁) * x + (a₂ * b₁ + b₂ * d₁)) /
      ((c₂ * a₁ + d₂ * c₁) * x + (c₂ * b₁ + d₂ * d₁)) := by
  rw [field_mobius_comp_den hden₁, field_mobius_comp_den hden₁, div_div_div_cancel_right₀ hden₁]

lemma arePolyHomographic_symm {Φ₁ Φ₂ : LaurentSeries k}
    (h : ArePolyHomographic Φ₁ Φ₂) :
    ArePolyHomographic Φ₂ Φ₁ := by
  rcases h with ⟨A, B, C, D, hdet, hden, rfl⟩
  have hdetL : polyToLaurent A * polyToLaurent D - polyToLaurent B * polyToLaurent C ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (polyToLaurent_eq_zero_iff _).not.mpr hdet
  refine ⟨D, -B, -C, A, by convert hdet using 1; ring, ?_, ?_⟩
  · rw [map_neg, field_mobius_inv_den hden]
    exact div_ne_zero hdetL hden
  · rw [map_neg, map_neg]
    exact field_mobius_inv_eq hden hdetL

lemma arePolyHomographic_trans {Φ₁ Φ₂ Φ₃ : LaurentSeries k}
    (h12 : ArePolyHomographic Φ₁ Φ₂) (h23 : ArePolyHomographic Φ₂ Φ₃) :
    ArePolyHomographic Φ₁ Φ₃ := by
  rcases h12 with ⟨A₁, B₁, C₁, D₁, hdet₁, hden₁, rfl⟩
  rcases h23 with ⟨A₂, B₂, C₂, D₂, hdet₂, hden₂, rfl⟩
  refine ⟨A₂ * A₁ + B₂ * C₁, A₂ * B₁ + B₂ * D₁, C₂ * A₁ + D₂ * C₁, C₂ * B₁ + D₂ * D₁, ?_, ?_, ?_⟩
  · have hmul :
        (A₂ * A₁ + B₂ * C₁) * (C₂ * B₁ + D₂ * D₁) -
          (A₂ * B₁ + B₂ * D₁) * (C₂ * A₁ + D₂ * C₁) =
        (A₂ * D₂ - B₂ * C₂) * (A₁ * D₁ - B₁ * C₁) := by ring
    rw [hmul]
    exact mul_ne_zero hdet₂ hdet₁
  · have hcomp := field_mobius_comp_den (a₁ := polyToLaurent A₁) (b₁ := polyToLaurent B₁)
      (c₁ := polyToLaurent C₁) (d₁ := polyToLaurent D₁) (c₂ := polyToLaurent C₂)
      (d₂ := polyToLaurent D₂) hden₁
    intro h0
    simp only [map_add, map_mul] at h0
    rw [h0, zero_div] at hcomp
    exact hden₂ hcomp
  · have hcomp := field_mobius_comp_eq (a₁ := polyToLaurent A₁) (b₁ := polyToLaurent B₁)
      (a₂ := polyToLaurent A₂) (b₂ := polyToLaurent B₂)
      (c₂ := polyToLaurent C₂) (d₂ := polyToLaurent D₂) hden₁
    simpa only [← map_mul, ← map_add] using hcomp

/-- Setoid of `PGL₂(k(X))` rational homography equivalence on `k((X⁻¹))`. -/
def polyHomographySetoid (k : Type*) [Field k] : Setoid (LaurentSeries k) where
  r := ArePolyHomographic
  iseqv := ⟨arePolyHomographic_refl, arePolyHomographic_symm, arePolyHomographic_trans⟩

/-- Continuum-witness strengthening of the affirmative resolution of **Adamczewski–Bugeaud (2007)
Question 2** over infinite fields (`Adv. Stud. Pure Math.` **49** (2007), 1–20, §2, eq. (2.2)). -/
def Claim.question2_powerSeries_continuum_nonhomographic.{u} : Prop :=
  ∀ {k : Type u} [Field k] [Infinite k] {Θ : LaurentSeries k},
    IsBadlyApproxSeries Θ →
    ∃ Φ : (ℕ → Bool) → LaurentSeries k,
      (∀ η : ℕ → Bool, IsBadlyApproxSeries (Φ η)) ∧
      (∀ η : ℕ → Bool, ArePolyLinearlyIndependent Θ (Φ η)) ∧
      (∀ η : ℕ → Bool, QuadraticLittlewoodSeriesBounded Θ (Φ η)) ∧
      (∀ η : ℕ → Bool, SatisfiesLittlewoodSeries Θ (Φ η)) ∧
      (∀ η : ℕ → Bool, ¬ ArePolyHomographic Θ (Φ η)) ∧
      (∀ η₁ η₂ : ℕ → Bool, η₁ ≠ η₂ → ¬ ArePolyHomographic (Φ η₁) (Φ η₂)) ∧
      Cardinal.mk (Quotient.mk (polyHomographySetoid k) '' Set.range Φ) =
        Cardinal.continuum

/-- Affirmative resolution of **Question 2** of Adamczewski and Bugeaud
(*Adv. Stud. Pure Math.* **49** (2007), 1–20, `arXiv:math/0511680`, §2, eq. (2.2)) over infinite
fields. -/
def Claim.question2_powerSeries_affirmative.{u} : Prop :=
  ∀ {k : Type u} [Field k] [Infinite k] {Θ : LaurentSeries k},
    IsBadlyApproxSeries Θ →
    ∃ Φ : LaurentSeries k,
      IsBadlyApproxSeries Φ ∧
      ArePolyLinearlyIndependent Θ Φ ∧
      QuadraticLittlewoodSeriesBounded Θ Φ ∧
      SatisfiesLittlewoodSeries Θ Φ ∧
      ¬ ArePolyHomographic Θ Φ

end TruthMines.Results.PowerSeriesLittlewood
