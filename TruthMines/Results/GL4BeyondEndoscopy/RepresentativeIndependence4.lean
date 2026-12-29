-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrbitalConjugacy4
public import TruthMines.Results.GL4BeyondEndoscopy.PrincipalWeylTrace4
public import TruthMines.Results.GL4BeyondEndoscopy.TrivialTraceDeterminantSlice4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticSignature4

/-! # The actual global representative-independent quartic term

No choice of a rational representative survives the complete factorized
regular elliptic term; finite local orbital measures are identified by
transport and the field and archimedean contributions depend only on the
characteristic polynomial. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Filter Set
open scoped Classical Matrix BigOperators Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- The frozen centralizer volume depends only on the actual rational
characteristic polynomial. The irreducibility proof supplies an instance,
not additional arithmetic data. -/
theorem centralizerTamagawaVolume4_eq_of_charpoly
    (γ γ' : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hγ : IsRegularEllipticGL4Q γ) (hγ' : IsRegularEllipticGL4Q γ')
    (hP : γ.val.charpoly = γ'.val.charpoly) :
    centralizerTamagawaVolume4 γ hγ = centralizerTamagawaVolume4 γ' hγ' := by
  let V (p : {P : ℚ[X] // Irreducible P}) : ℝ :=
    let P := p.val
    letI : Fact (Irreducible P) := ⟨p.property⟩
    letI : CharZero (AdjoinRoot P) := ⟨fun m n h => by
      apply Nat.cast_injective (R := ℚ)
      apply RingHom.injective (algebraMap ℚ (AdjoinRoot P))
      simpa only [map_natCast] using h⟩
    letI : FiniteDimensional ℚ (AdjoinRoot P) := (AdjoinRoot.powerBasis p.property.ne_zero).finite
    letI : NumberField (AdjoinRoot P) := {}
    ((Idele.classSlice (AdjoinRoot P))
      {t : Idele (AdjoinRoot P) | Idele.moduleCharacter t ∈ Set.Icc (1 : ℝ) (Real.exp 1)}).toReal
  change V ⟨γ.val.charpoly,hγ⟩ = V ⟨γ'.val.charpoly,hγ'⟩
  exact congrArg V (Subtype.ext hP)

theorem archOrbitalIntegral4_eq_of_charpoly
    (γ γ' : Matrix.GeneralLinearGroup (Fin 4) ℚ) (f : RealGL4 → ℂ)
    (hP : γ.val.charpoly = γ'.val.charpoly) :
    archOrbitalIntegral4 γ f = archOrbitalIntegral4 γ' f := by
  unfold archOrbitalIntegral4
  rw [hP]

/-- All representatives of an actual rational regular elliptic class give
the same volume times the archimedean and finite orbital integrals. -/
theorem regularEllipticClassTerm4_eq_rep (p : ℕ) (hp : p.Prime) (k : ℕ) (f : RealGL4 → ℂ)
    (c : RegularEllipticConjClass4) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hc : ConjClasses.mk γ = c.1) (hγ : IsRegularEllipticGL4Q γ) :
    regularEllipticClassTerm4 p hp k f c =
      ((centralizerTamagawaVolume4 γ hγ : ℝ) : ℂ) * archOrbitalIntegral4 γ f *
        ∏' v : FinPlace ℚ, padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v) := by
  let γ₀ := c.2.choose
  have hc₀ : ConjClasses.mk γ₀ = c.1 := c.2.choose_spec.1
  have hγ₀ : IsRegularEllipticGL4Q γ₀ := c.2.choose_spec.2
  have hconj : IsConj γ₀ γ := ConjClasses.mk_eq_mk_iff_isConj.mp (hc₀.trans hc.symm)
  obtain ⟨r,hr⟩ := isConj_iff.mp hconj
  have hP : γ₀.val.charpoly = γ.val.charpoly := by
    rw [← hr,gl4_groupConj_charpoly]
  have hvol := centralizerTamagawaVolume4_eq_of_charpoly γ₀ γ hγ₀ hγ hP
  have harch := archOrbitalIntegral4_eq_of_charpoly γ₀ γ f hP
  have hprod : (fun v : FinPlace ℚ => padicOrbitalIntegral4 v γ₀ (beLocalTestFunction4 p hp k v)) =
      fun v : FinPlace ℚ => padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v) := by
    funext v
    rw [←hr]
    exact padicOrbitalIntegral4_conj v γ₀ r hγ₀ _ (beLocalTestFunction4_measurable p hp k v)
  change ((centralizerTamagawaVolume4 γ₀ hγ₀ : ℝ) : ℂ)*archOrbitalIntegral4 γ₀ f*
    (∏' v : FinPlace ℚ, padicOrbitalIntegral4 v γ₀ (beLocalTestFunction4 p hp k v)) = _
  rw [hvol,harch]
  congr 1
  exact congrArg tprod hprod

/-- The entire third clause of the frozen GL4 statement. -/
theorem clause3_gl4_complete (f_inf : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f_inf) :
    archTrivialTrace4 f_inf = archDiscMomentTotal4 f_inf 0 ∧
    (archPrincipalSeriesTrace4 f_inf =
      (24 : ℂ) *
        ∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
          ∫ b : Fin 3 → ℝ,
            if IsSplitQuarticPoint b ε then realOrbitalAtCoeff4 f_inf b ε else 0) ∧
    (∀ (b : Fin 3 → ℝ) (c : ℝ), quarticDiscPoly b c ≠ 0 → c ≠ 0 →
      (¬ (IsSplitQuarticPoint b c ∧ IsMixedQuarticPoint b c) ∧
       ¬ (IsSplitQuarticPoint b c ∧ IsEllipticQuarticPoint b c) ∧
       ¬ (IsMixedQuarticPoint b c ∧ IsEllipticQuarticPoint b c)) ∧
      ((IsSplitQuarticPoint b c ∧ ∃ t : splitTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c) ∨
       (IsMixedQuarticPoint b c ∧ ∃ t : mixedTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c) ∨
       (IsEllipticQuarticPoint b c ∧ ∃ t : ellipticTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c)) ∧
      (∀ t : splitTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c →
        IsSplitQuarticPoint b c ∧ realOrbitalAtCoeff4 f_inf b c = splitTorusOrbital4 f_inf t) ∧
      (∀ t : mixedTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c →
        IsMixedQuarticPoint b c ∧ realOrbitalAtCoeff4 f_inf b c = mixedTorusOrbital4 f_inf t) ∧
      (∀ t : ellipticTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c →
        IsEllipticQuarticPoint b c ∧ realOrbitalAtCoeff4 f_inf b c = ellipticTorusOrbital4 f_inf t)) ∧
    (∀ (p : ℕ) (hp : p.Prime) (k : ℕ) (c : RegularEllipticConjClass4)
       (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ),
      ConjClasses.mk γ = c.1 → ∀ (hγ : IsRegularEllipticGL4Q γ),
      (∀ᶠ v : FinPlace ℚ in cofinite,
        padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v) = 1) ∧
      Multipliable (fun v : FinPlace ℚ =>
        padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v)) ∧
      regularEllipticClassTerm4 p hp k f_inf c =
        ((centralizerTamagawaVolume4 γ hγ : ℝ) : ℂ) *
          archOrbitalIntegral4 γ f_inf *
          ∏' v : FinPlace ℚ, padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v)) := by
  refine ⟨archTrivialTrace4_eq_discMoment_zero f_inf hf,
    archPrincipalSeriesTrace4_eq_splitOrbital f_inf hf,clause3_quarticSignature_partition f_inf,?_⟩
  intro p hp k c γ hc hγ
  exact ⟨eventual_padicOrbitalIntegral4_one p hp k γ hγ,
    multipliable_padicOrbitalIntegral4 p hp k γ hγ,
    regularEllipticClassTerm4_eq_rep p hp k f_inf c γ hc hγ⟩

end TruthMines.Results.GL4BeyondEndoscopy
