/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspPoleCriterion
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.FullCenterPairing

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

/-- The twisted integral is taken on the true full central quotient, with its compact
center fiber of probability mass one. -/
theorem globalRankinSelbergUnitary_eq_fullCenter_integral [CompactSpace (normOneIdeleClass K)]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (τ : ℝ) (f h : GlobalRapidInput μ) {s : ℂ}
    (hs : ω = 1 → s + mirabolicUnitaryShift n τ ≠ 0 ∧ s + mirabolicUnitaryShift n τ ≠ 1) :
    globalRankinSelbergUnitary Φ ω τ f h s =
      ∫ z, rsFullCenterIntegrand Φ ω f h (s+mirabolicUnitaryShift n τ) hn z
        ∂fullCenterAutomorphicMeasure hn μ :=
  globalRankinSelberg_eq_fullCenter_integral Φ ω f h _ hn hΦ hs

omit [μ.IsHaarMeasure] in
/-- On every representative the integrand is the ordinary product of the two
automorphic functions and the actual unitary-twisted Eisenstein series, whenever
the central character of the product equals the character used in that series. -/
theorem rsUnitaryFullCenterIntegrand_eq_actual [CompactSpace (normOneIdeleClass K)]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (τ : ℝ) (f h : GlobalRapidInput μ) (s : ℂ)
    (hχ : ∀ t g, f.toFun (scalarAdelicGL n t * g) * starRingEnd ℂ (h.toFun (scalarAdelicGL n t * g)) =
      ((ω t : ℂ) * (Idele.moduleCharacter t : ℂ)^((τ : ℂ)*Complex.I)) *
        (f.toFun g * starRingEnd ℂ (h.toFun g))) (g : AdelicGL n K) :
    rsFullCenterIntegrand Φ ω f h (s+mirabolicUnitaryShift n τ) hn
      (TruthMines.Core.MeasureTheory.InverseCoset.inverseCoset (rationalFullCenter n K) g) =
        (f.toFun g * starRingEnd ℂ (h.toFun g)) * mirabolicEisensteinUnitaryTwist Φ ω τ g s := by
  apply rsFullCenterIntegrand_eq_extension Φ ω f h _ hn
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
    have ht : AnalyticAt ℂ (fun z : ℂ => z + δ) 1 := analyticAt_id.add analyticAt_const
    apply hp
    exact AnalyticAt.comp (f := fun z : ℂ => z + δ) (x := (1 : ℂ))
      (analyticAt_globalRankinSelberg hn hΦ ω f h he) ht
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

/-- Ratio factor evaluated on the logarithmic split section of the adelic center. -/
def splitCenterCharacterFactor (n : ℕ) (ω : CFT.Hecke K) (τ t : ℝ) : ℂ :=
  (ω (realCenterIdele (K := K) (t / ((Module.finrank ℚ K : ℝ) * (n : ℝ)))) : ℂ) *
    Complex.exp (mirabolicUnitaryShift n τ * (t : ℂ))

@[simp] theorem splitCenterCharacterFactor_one_zero (n : ℕ) (t : ℝ) :
    splitCenterCharacterFactor n (1 : CFT.Hecke K) 0 t = 1 := by
  simp [splitCenterCharacterFactor,mirabolicUnitaryShift]

private theorem cuspUnitaryPoleParameters (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (τ : ℝ) (f h : squareIntegrableCusp μ)
    (hf : HasQuotientHeightMoments μ f.val.val) (hh : HasQuotientHeightMoments μ h.val.val)
    (hp : ¬ AnalyticAt ℂ (globalRankinSelbergUnitary Φ ω τ
      (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh)) 1) : ω = 1 ∧ τ = 0 :=
  globalRankinSelbergUnitary_pole_at_one_parameters (K := K) (n := n) (μ := μ) (Φ := Φ)
    hn hΦ ω τ (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh) hp

set_option maxHeartbeats 85000 in
/-- Jacquet–Shalika's pole-detection direction allows two different split-central
realizations at the outset. The ratio of their split-central characters is specified
on the actual common real split section. A pole at one forces those characters to
agree and produces an adelic unitary intertwiner, not merely equality of labels. -/
theorem cuspPair_unitary_pole_at_one_implies_equivalent (hn : 1 ≤ n)
    (χ₁ χ₂ : Multiplicative ℝ →* Circle) (τ : ℝ)
    (S T : ClosedSubmodule ℂ (cuspHilbert μ)) [Nontrivial S]
    (hS : ∀ g v, v ∈ S → cuspHilbertAction μ hn χ₁ g v ∈ S)
    (hT : ∀ g v, v ∈ T → cuspHilbertAction μ hn χ₂ g v ∈ T)
    (hIrS : HasDenseNonzeroOrbitSpan (G := AdelicGL n K) (E := ↥S) (closedAction (cuspHilbertAction μ hn χ₁) S hS))
    (hIrT : HasDenseNonzeroOrbitSpan (G := AdelicGL n K) (E := ↥T) (closedAction (cuspHilbertAction μ hn χ₂) T hT))
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (f h : squareIntegrableCusp μ)
    (hf : HasQuotientHeightMoments μ f.val.val) (hh : HasQuotientHeightMoments μ h.val.val)
    (x : S) (y : T) (hx : x.val.val = cuspToL2 μ f) (hy : y.val.val = cuspToL2 μ h)
    (hchars : ∀ t : ℝ, (χ₁ (Multiplicative.ofAdd t) : ℂ) =
      splitCenterCharacterFactor n ω τ t * (χ₂ (Multiplicative.ofAdd t) : ℂ))
    (hp : ¬ AnalyticAt ℂ (globalRankinSelbergUnitary Φ ω τ
      (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh)) 1) :
    ω = 1 ∧ τ = 0 ∧ χ₁ = χ₂ ∧
      HasUnitaryIntertwiner (G := AdelicGL n K) (E := ↥S) (F := ↥T)
        (closedAction (cuspHilbertAction μ hn χ₁) S hS)
        (closedAction (cuspHilbertAction μ hn χ₂) T hT) := by
  have hpar : ω = 1 ∧ τ = 0 := cuspUnitaryPoleParameters (K := K) (n := n) (μ := μ) (Φ := Φ)
    hn hΦ ω τ f h hf hh hp
  have hω : ω = 1 := hpar.1
  have hτ : τ = 0 := hpar.2
  have hc : χ₁ = χ₂ := by
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    simpa only [hω,hτ,splitCenterCharacterFactor_one_zero,one_mul,Multiplicative.ofAdd_toAdd] using hchars x.toAdd
  subst χ₂
  have h0 : ¬ AnalyticAt ℂ (globalRankinSelberg Φ 1
    (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh)) 1 := by
    simpa only [hω,hτ,globalRankinSelbergUnitary_zero] using hp
  exact ⟨hω,hτ,rfl,(cuspPair_not_analytic_implies_equivalent hn χ₁ S T hS hT hIrS hIrT
    hΦ 1 f h hf hh x y hx hy h0).2.2⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
