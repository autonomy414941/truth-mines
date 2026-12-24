/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspPoleCriterion
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.FullCenterPairing

/-! # Unitary norm twists and detection of the split central character
A finite-order central character may be multiplied by any imaginary power of the
idèle norm. The actual twisted Mellin kernel, not a new meromorphic axiom, gives the
spectral displacement, and the two translated pole criteria retain the actual
Petersson and Schwartz–Bruhat factors.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open NumberField MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure]

/-- The integral normalized by the character `ω |·|^(iτ)`. On determinant norm one
the compensating determinant power in the actual Eisenstein kernel is exactly one. -/
def globalRankinSelbergUnitary (Φ : (Fin n → Adele K) → ℂ) (ω : CFT.Hecke K) (τ : ℝ)
    (f h : GlobalRapidInput μ) (s : ℂ) : ℂ :=
  globalRankinSelberg Φ ω f h (s + mirabolicUnitaryShift n τ)

@[simp] theorem globalRankinSelbergUnitary_zero (Φ : (Fin n → Adele K) → ℂ)
    (ω : CFT.Hecke K) (f h : GlobalRapidInput μ) :
    globalRankinSelbergUnitary Φ ω 0 f h = globalRankinSelberg Φ ω f h := by
  funext z
  simp [globalRankinSelbergUnitary,mirabolicUnitaryShift]

/-- The shifted meromorphic function is the ordinary integral of the actual twisted
Eisenstein kernel off its possible translated poles. -/
theorem globalRankinSelbergUnitary_eq_integral (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ}
    (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (ω : CFT.Hecke K) (τ : ℝ)
    (f h : GlobalRapidInput μ) {s : ℂ}
    (hs : ω = 1 → s + mirabolicUnitaryShift n τ ≠ 0 ∧ s + mirabolicUnitaryShift n τ ≠ 1) :
    globalRankinSelbergUnitary Φ ω τ f h s =
      ∫ g in exactDomain (rationalNormOneGL n K).range,
        (f.toFun g.val * starRingEnd ℂ (h.toFun g.val)) *
          mirabolicEisensteinUnitaryTwist Φ ω τ g.val s ∂μ := by
  rw [globalRankinSelbergUnitary,globalRankinSelberg_eq_integral_mirabolicEisenstein hn hΦ ω f h hs]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => ?_
  change _ * mirabolicEisenstein Φ ω g.val (s + mirabolicUnitaryShift n τ) =
    _ * (((determinantModulus n K g.val : ℝ) : ℂ)^(-mirabolicUnitaryShift n τ) * _)
  rw [show determinantModulus n K g.val = 1 from g.property]
  simp

private theorem scalarModulus_cpow_neg_shift (hn : 1 ≤ n) (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    ((↑(x^n) : ℂ)) ^ (-mirabolicUnitaryShift n τ) = ((x : ℂ)^((τ : ℂ)*Complex.I))⁻¹ := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ((↑(x^n) : ℂ)) ^ (-mirabolicUnitaryShift n τ)
      = (x : ℂ)^((n : ℂ)*(-mirabolicUnitaryShift n τ)) := by
          simpa only [Real.rpow_natCast,Complex.ofReal_natCast] using
            (Complex.cpow_mul_ofReal_nonneg hx.le (n : ℝ) (-mirabolicUnitaryShift n τ)).symm
    _ = ((x : ℂ)^((τ : ℂ)*Complex.I))⁻¹ := by
      rw [← Complex.cpow_neg]; congr 1; unfold mirabolicUnitaryShift; field_simp

/-- The central transformation law of the actual generally infinite-order kernel. -/
theorem mirabolicEisensteinUnitaryTwist_scalarAdelicGL (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (τ : ℝ) (t : Idele K) (g : AdelicGL n K) (s : ℂ) :
    mirabolicEisensteinUnitaryTwist Φ ω τ (scalarAdelicGL n t * g) s =
      ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ)^((τ : ℂ)*Complex.I))⁻¹ *
        mirabolicEisensteinUnitaryTwist Φ ω τ g s := by
  unfold mirabolicEisensteinUnitaryTwist
  rw [map_mul,show determinantModulus n K (scalarAdelicGL n t) = _ from determinantModulus_scalar n t,
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (pow_nonneg (Idele.moduleCharacter_pos t).le n)
      (determinantModulus_pos g).le,scalarModulus_cpow_neg_shift hn τ (Idele.moduleCharacter_pos t),
    mirabolicEisenstein_scalarAdelicGL hn hΦ, mul_inv_rev]
  ring

/-- The twisted integral on the true full central quotient is the product of
the actual two automorphic functions and the actual unitary-twisted kernel. -/
theorem globalRankinSelbergUnitary_eq_fullCenter_integral [CompactSpace (normOneIdeleClass K)]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (τ : ℝ) (f h : GlobalRapidInput μ) (s : ℂ)
    (hs : ω = 1 → s + mirabolicUnitaryShift n τ ≠ 0 ∧ s + mirabolicUnitaryShift n τ ≠ 1)
    (hχ : ∀ t g, f.toFun (scalarAdelicGL n t * g) * starRingEnd ℂ (h.toFun (scalarAdelicGL n t * g)) =
      ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ)^((τ : ℂ)*Complex.I)) *
        (f.toFun g * starRingEnd ℂ (h.toFun g))) :
    globalRankinSelbergUnitary Φ ω τ f h s =
      ∫ q : fullCenterQuotient n K,
        (f.toFun q.out⁻¹ * starRingEnd ℂ (h.toFun q.out⁻¹)) * mirabolicEisensteinUnitaryTwist Φ ω τ q.out⁻¹ s
          ∂fullCenterAutomorphicMeasure hn μ := by
  apply globalRankinSelberg_eq_fullCenter_extension Φ ω f h _ hn hΦ hs
    (fun u => (f.toFun u * starRingEnd ℂ (h.toFun u)) * mirabolicEisensteinUnitaryTwist Φ ω τ u s)
  · intro x
    simp only [mirabolicEisensteinUnitaryTwist,show determinantModulus n K x.val = 1 from x.property,
      Complex.ofReal_one,Complex.one_cpow,one_mul,rsCenterProduct]
  · intro t x
    rw [hχ,mirabolicEisensteinUnitaryTwist_scalarAdelicGL hn hΦ]
    let u := (ω t : ℂ) * (Idele.moduleCharacter t : ℂ)^((τ : ℂ)*Complex.I)
    have hu : u ≠ 0 := mul_ne_zero (by exact_mod_cast ω.ne_zero t)
      ((Complex.cpow_ne_zero_iff).mpr (Or.inl (Complex.ofReal_ne_zero.mpr (Idele.moduleCharacter_pos t).ne')))
    change (u * _) * (u⁻¹ * _) = _
    rw [mul_mul_mul_comm,mul_inv_cancel₀ hu,one_mul]

theorem globalRankinSelbergUnitary_functional_equation (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (τ : ℝ) (f h : GlobalRapidInput μ) (s : ℂ) :
    globalRankinSelbergUnitary Φ ω τ f h s =
      globalRankinSelbergUnitary (vecFourier (Fin n) K Φ) ω⁻¹ (-τ)
        f.contragredient h.contragredient (1-s) := by
  rw [globalRankinSelbergUnitary,globalRankinSelberg_functional_equation hn hΦ,
    globalRankinSelbergUnitary, mirabolicUnitaryShift_neg]; congr 1; ring

/-- Complete simple-pole classification for a finite-order character times any
imaginary power of the idelic norm. The two possible poles are translated by the
Mellin shift; the ordinary and Fourier values of the test distinguish them.
This is not a statement about Euler products or cuspidal representations. -/
theorem globalRankinSelbergUnitary_simplePole_iff (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (τ : ℝ) (f h : GlobalRapidInput μ) (s : ℂ) :
    meromorphicOrderAt (globalRankinSelbergUnitary Φ ω τ f h) s = (-1 : ℤ) ↔
      ω = 1 ∧ normOneInner f h ≠ 0 ∧
      ((s + mirabolicUnitaryShift n τ = 1 ∧ vecFourier (Fin n) K Φ 0 ≠ 0) ∨
       (s + mirabolicUnitaryShift n τ = 0 ∧ Φ 0 ≠ 0)) := by
  let z := s + mirabolicUnitaryShift n τ
  change meromorphicOrderAt (globalRankinSelberg Φ ω f h ∘ (· + mirabolicUnitaryShift n τ)) s =
    (-1 : ℤ) ↔ _
  rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]
  change meromorphicOrderAt (globalRankinSelberg Φ ω f h) z = (-1 : ℤ) ↔
    ω = 1 ∧ normOneInner f h ≠ 0 ∧
      ((z = 1 ∧ vecFourier (Fin n) K Φ 0 ≠ 0) ∨ (z = 0 ∧ Φ 0 ≠ 0))
  have hreg {χ : CFT.Hecke K} (hgood : χ = 1 → z ≠ 0 ∧ z ≠ 1) :
      meromorphicOrderAt (globalRankinSelberg Φ χ f h) z ≠ (-1 : ℤ) := by
    have hh := (analyticAt_globalRankinSelberg hn hΦ χ f h hgood).meromorphicOrderAt_nonneg
    intro hp
    rw [hp] at hh
    exact (by decide : ¬ (0 : ℤ) ≤ -1) (WithTop.coe_le_coe.mp hh)
  by_cases hω : ω = 1
  · subst ω
    have hcrit := globalRankinSelberg_simplePoles_iff hn hΦ f h
    by_cases h₁ : z = 1
    · rw [h₁]
      simpa only [true_and, one_ne_zero, false_and, or_false] using hcrit.1.trans and_comm
    by_cases h₀ : z = 0
    · rw [h₀]
      simpa only [true_and, zero_ne_one, false_and, false_or] using hcrit.2.trans and_comm
    refine ⟨fun hp => (hreg (χ := 1) (fun _ => ⟨h₀,h₁⟩) hp).elim, ?_⟩
    rintro ⟨_,_,⟨hz,_⟩ | ⟨hz,_⟩⟩
    · exact (h₁ hz).elim
    · exact (h₀ hz).elim
  · exact ⟨fun hp => (hreg (fun e => (hω e).elim) hp).elim, fun v => (hω v.1).elim⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
