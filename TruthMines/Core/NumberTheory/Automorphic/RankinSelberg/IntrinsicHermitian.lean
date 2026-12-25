/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.UnramifiedEqualRank
public import TruthMines.Core.NumberTheory.Automorphic.Global.UnitarySatakeRoots

/-! # The actual local Hermitian zeta integral on normalized Whittaker functions -/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open scoped Classical BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
/-- Conjugating a spherical Whittaker function for the actual unitary
standard character gives a spherical Whittaker function for its inverse. -/
theorem intrinsicWhittaker_conj_standard {W : FinitePlaceGL (n+1) v→ℂ}
    (hW : IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) W) :
    IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v)⁻¹
      (fun g=>star (W g)) := by
  constructor
  · intro u g
    let z : ℂˣ := StandardCharacter.standardGenericCharacter v u
    have hz : ‖(z : ℂ)‖=1 := by
      change ‖(Place.fin v).psi (StandardCharacter.simpleRootSum u)‖=1
      exact Place.norm_psi _ _
    have hstar : star (z : ℂ)=((z⁻¹ : ℂˣ) : ℂ) := by
      apply mul_left_cancel₀ z.ne_zero
      change (z:ℂ)*(starRingEnd ℂ) (z:ℂ)=(z:ℂ)*↑z⁻¹
      rw [Complex.mul_conj',hz]
      simp
    rw [hW.left]
    change (starRingEnd ℂ) ((z : ℂ)*W g)=_
    rw [map_mul]
    change star (z : ℂ)*star (W g)=((z⁻¹ : ℂˣ) : ℂ)*star (W g)
    rw [hstar]
  · intro k g
    rw [hW.right]

/-- The genuine minuscule equations conjugate the inducing roots, with
the real normalization factor unchanged. -/
theorem intrinsicMinuscule_conj {W : FinitePlaceGL (n+1) v→ℂ}
    (α : Fin (n+1)→ℂˣ)
    (hW : HasMinusculeEigenvalues v α W) :
    HasMinusculeEigenvalues v (fun i=>Units.map (starRingEnd ℂ).toMonoidHom (α i))
      (fun g=>star (W g)) := by
  intro I g
  have hcoef :=
    parameterCharacter_conj_elementary (SatakeParameter.ofInducingValues α) I.card
  rw [conj_ofInducingValues,parameterCharacter_ofInducingValues,parameterCharacter_ofInducingValues,
    evaluateSymmetricLaurent_elementary,evaluateSymmetricLaurent_elementary] at hcoef
  have hr : star (residueCardSqrt v : ℂ)=(residueCardSqrt v : ℂ) := by
    change star ((Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ))=((Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ))
    simp
  have h := congrArg star (hW I g)
  simpa only [star_sum,star_mul',star_pow,hr,←hcoef] using h


/-- Two genuine normalized spherical Whittaker functions for the same
standard local character have the classical Hermitian Rankin–Selberg
Euler integral, with no nonzero induced Jacquet-vector normalization
premise. The second parameter is conjugated. -/
theorem intrinsicEqualRankZeta_normalized_hermitian
    {W V : FinitePlaceGL (n+1) v→ℂ}
    (hψ : IsConductorZero v (StandardCharacter.standardGenericCharacter (n:=n+1) v))
    (hW : IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) W)
    (hV : IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) V)
    (α β : Fin (n+1)→ℂˣ)
    (hWE : HasMinusculeEigenvalues v α W) (hVE : HasMinusculeEigenvalues v β V)
    (hW1 : W 1=1) (hV1 : V 1=1) (s : ℂ)
    (hs : ∀ i j : Fin (n+1),
      ‖(α i : ℂ)*star (β j : ℂ)*(spectralUnit v s : ℂ)‖<1) :
    Integrable (intrinsicEqualRankIntegrand v W (fun x=>star (V x)) s)
      (leftUnipotentQuotientMeasure (n+1) v) ∧
    (∫ q,intrinsicEqualRankIntegrand v W (fun x=>star (V x)) s q
      ∂leftUnipotentQuotientMeasure (n+1) v) =
      (((SatakeParameter.ofInducingValues α).tensor (SatakeParameter.ofInducingValues β).conj).eulerDen v s)⁻¹ := by
  let β' := fun i=>Units.map (starRingEnd ℂ).toMonoidHom (β i)
  have hV' := intrinsicWhittaker_conj_standard v hV
  have hE' := intrinsicMinuscule_conj v β hVE
  have hs' : ∀ i j : Fin (n+1), ‖(α i : ℂ)*(β' j : ℂ)*(spectralUnit v s : ℂ)‖<1 := hs
  refine ⟨intrinsicEqualRankZeta_integrable v hW hV' hψ α β' hWE hE' s hs',?_⟩
  rw [intrinsicEqualRankZeta_tensor v hW hV' hψ α β' hWE hE'
    (SatakeParameter.ofInducingValues α) (SatakeParameter.ofInducingValues β') rfl rfl s hs',
    hW1,hV1,star_one,one_mul,one_mul,←conj_ofInducingValues]

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
end
