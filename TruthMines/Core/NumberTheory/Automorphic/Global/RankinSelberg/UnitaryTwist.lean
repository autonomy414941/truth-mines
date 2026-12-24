/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspPoleCriterion

/-! # Unitary norm twists and detection of the split central character
A finite-order central character may be multiplied by any imaginary power of the
idèle norm. The actual twisted Mellin kernel, not a new meromorphic axiom, gives the
spectral displacement. In particular an unshifted pole at one detects a trivial
real split parameter as well as a trivial finite-order part.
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
  rw [mirabolicEisensteinUnitaryTwist,show determinantModulus n K g.val = 1 from g.property]
  simp

theorem globalRankinSelbergUnitary_functional_equation (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (τ : ℝ) (f h : GlobalRapidInput μ) (s : ℂ) :
    globalRankinSelbergUnitary Φ ω τ f h s =
      globalRankinSelbergUnitary (vecFourier (Fin n) K Φ) ω⁻¹ (-τ)
        f.contragredient h.contragredient (1-s) := by
  rw [globalRankinSelbergUnitary,globalRankinSelberg_functional_equation hn hΦ,
    globalRankinSelbergUnitary, mirabolicUnitaryShift_neg]; congr 1; ring

/-- A pole at the *unshifted* point one for a unitary norm twist forces both parts
of the twist to be trivial. This includes infinite-order characters of the form
`ω |·|^(iτ)`; it does not identify all unitary characters of the norm-one class group. -/
theorem globalRankinSelbergUnitary_pole_at_one_parameters (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (τ : ℝ) (f h : GlobalRapidInput μ)
    (hp : ¬ AnalyticAt ℂ (globalRankinSelbergUnitary Φ ω τ f h) 1) :
    ω = 1 ∧ τ = 0 := by
  let δ := mirabolicUnitaryShift n τ
  have hbad : ¬ (ω = 1 → (1 : ℂ)+δ ≠ 0 ∧ (1 : ℂ)+δ ≠ 1) := by
    intro he
    exact hp ((analyticAt_globalRankinSelberg hn hΦ ω f h he).comp
      (analyticAt_id.add (analyticAt_const (v := δ))))
  have hzero : (1 : ℂ)+δ ≠ 0 := by
    intro e
    have he := congrArg Complex.re e
    simp [δ] at he
  by_cases hω : ω = 1
  · refine ⟨hω,?_⟩
    by_contra ht
    apply hbad
    refine fun _ => ⟨hzero,?_⟩
    intro he
    have hδ : δ = 0 := by linear_combination he
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnum : (τ : ℂ)*Complex.I = 0 := (div_eq_zero_iff.mp hδ).resolve_right hn'
    exact ht (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_right Complex.I_ne_zero))
  · exact (hbad (fun he => (hω he).elim)).elim

/-- Jacquet–Shalika's pole-detection direction allows two different split-central
realizations at the outset. The ratio of their split-central characters is specified
on the actual common real split section. A pole at one forces those characters to
agree and produces an adelic unitary intertwiner, not merely equality of labels. -/
theorem cuspPair_unitary_pole_at_one_implies_equivalent (hn : 1 ≤ n)
    (χ₁ χ₂ : Multiplicative ℝ →* Circle) (τ : ℝ)
    (S T : ClosedSubmodule ℂ (cuspHilbert μ)) [Nontrivial S]
    (hS : ∀ g v, v ∈ S → cuspHilbertAction μ hn χ₁ g v ∈ S)
    (hT : ∀ g v, v ∈ T → cuspHilbertAction μ hn χ₂ g v ∈ T)
    (hIrS : ∀ x : S, x ≠ 0 → (Submodule.span ℂ
      (Set.range fun g => closedAction (cuspHilbertAction μ hn χ₁) S hS g x)).topologicalClosure = ⊤)
    (hIrT : ∀ x : T, x ≠ 0 → (Submodule.span ℂ
      (Set.range fun g => closedAction (cuspHilbertAction μ hn χ₂) T hT g x)).topologicalClosure = ⊤)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (f h : squareIntegrableCusp μ)
    (hf : HasQuotientHeightMoments μ f.val.val) (hh : HasQuotientHeightMoments μ h.val.val)
    (x : S) (y : T) (hx : x.val.val = cuspToL2 μ f) (hy : y.val.val = cuspToL2 μ h)
    (hchars : ∀ t : ℝ, (χ₁ (Multiplicative.ofAdd t) : ℂ) =
      (ω (realCenterIdele (K := K) (t / (Module.finrank ℚ K * n))) : ℂ) *
      Complex.exp (mirabolicUnitaryShift n τ * (t : ℂ)) * (χ₂ (Multiplicative.ofAdd t) : ℂ))
    (hp : ¬ AnalyticAt ℂ (globalRankinSelbergUnitary Φ ω τ
      (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh)) 1) :
    ω = 1 ∧ τ = 0 ∧ χ₁ = χ₂ ∧
      ∃ U : S ≃ₗᵢ[ℂ] T, ∀ g v, U (closedAction (cuspHilbertAction μ hn χ₁) S hS g v) =
        closedAction (cuspHilbertAction μ hn χ₂) T hT g (U v) := by
  obtain ⟨rfl,rfl⟩ := globalRankinSelbergUnitary_pole_at_one_parameters hn hΦ ω τ _ _ hp
  have hc : χ₁ = χ₂ := by
    ext x
    simpa [mirabolicUnitaryShift] using hchars x.toAdd
  subst χ₂
  have h0 : ¬ AnalyticAt ℂ (globalRankinSelberg Φ 1
    (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh)) 1 := by
    simpa [globalRankinSelbergUnitary,mirabolicUnitaryShift] using hp
  exact ⟨rfl,rfl,rfl,(cuspPair_not_analytic_implies_equivalent hn χ₁ S T hS hT hIrS hIrT
    hΦ 1 f h hf hh x y hx hy h0).2.2⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
