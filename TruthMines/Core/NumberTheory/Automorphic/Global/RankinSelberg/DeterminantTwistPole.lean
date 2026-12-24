/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.PeterssonResidue
public import TruthMines.Core.NumberTheory.Automorphic.Global.HeckeDeterminantTwist
import TruthMines.Core.NumberTheory.Arith.CFT.HeckeFinite

/-! # Finite-order determinant twists in the actual global integral
The character has modulus one on the genuine adelic group, so neither the square
moments nor the rational quotient measure changes. Twisting one input detects the
twisted Petersson pairing; simultaneously twisting both preserves the global integral.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open NumberField MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped InnerProductSpace ComplexConjugate
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure]

private theorem norm_heckeDetCharacter (η : CFT.Hecke K) (g : AdelicGL n K) :
    ‖(heckeDetCharacter n η g : ℂ)‖ = 1 :=
  η.norm_coe_apply _

/-- The existing determinant twist preserves square-integrable cuspidal functions. -/
def squareCuspDetTwist (η : CFT.Hecke K) (f : squareIntegrableCusp μ) :
    squareIntegrableCusp μ :=
  ⟨heckeDetTwist η f.val, f.property.congr_norm
    (continuous_descentCusp _).aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
      obtain ⟨g,rfl⟩ := inverseCoset_surj (rationalNormOneGL n K).range q
      simp only [descentCusp_inverseCoset]
      change ‖f.val.val g.val‖ = ‖(heckeDetCharacter n η g.val : ℂ) * f.val.val g.val‖
      rw [norm_mul,norm_heckeDetCharacter,one_mul])⟩

omit [μ.IsHaarMeasure] in
/-- The unitary determinant character preserves every intrinsic height moment. -/
theorem heightMoments_detTwist (η : CFT.Hecke K) (f : squareIntegrableCusp μ)
    (hf : HasQuotientHeightMoments μ f.val.val) :
    HasQuotientHeightMoments μ (squareCuspDetTwist η f).val.val := by
  intro N
  change IntegrableOn (fun g : normOneGL n K => ‖(heckeDetCharacter n η g.val : ℂ) *
      f.val.val g.val‖ ^ 2 * (quotientGLHeight g.val)^N) _ μ
  simp only [norm_mul,norm_heckeDetCharacter,one_mul]
  exact hf N

/-- Simultaneously twisting the true cuspidal vectors by the same finite-order
character leaves the meromorphically normalized pairing unchanged on the whole plane. -/
theorem globalRankinSelberg_detTwist_both (η ω : CFT.Hecke K) (Φ : (Fin n → Adele K) → ℂ)
    (f h : squareIntegrableCusp μ) (hf : HasQuotientHeightMoments μ f.val.val)
    (hh : HasQuotientHeightMoments μ h.val.val) :
    globalRankinSelberg Φ ω
      (GlobalRapidInput.ofCusp μ _ (heightMoments_detTwist η f hf))
      (GlobalRapidInput.ofCusp μ _ (heightMoments_detTwist η h hh)) =
    globalRankinSelberg Φ ω (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh) := by
  unfold globalRankinSelberg
  congr 1
  funext s
  unfold globalRankinSelbergRaw
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  let u : ℂ := heckeDetCharacter n η g.val
  change ((u * f.val.val g.val) * starRingEnd ℂ (u * h.val.val g.val)) * _ =
    (f.val.val g.val * starRingEnd ℂ (h.val.val g.val)) * _
  have hu : starRingEnd ℂ u * u = 1 := by
    rw [Complex.conj_mul',norm_heckeDetCharacter]
    norm_num
  rw [map_mul]
  linear_combination (f.val.val g.val * starRingEnd ℂ (h.val.val g.val) *
    mirabolicCompletedNum Φ ω g.val (mirabolicBaseIdele K) s) * hu

/-- A one-sided twist tests its *actual* Petersson overlap. A pole is not asserted
merely from equality of local labels. -/
theorem cuspPair_detTwist_simplePole_iff (hn : 1 ≤ n) (η : CFT.Hecke K)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (f h : squareIntegrableCusp μ) (hf : HasQuotientHeightMoments μ f.val.val)
    (hh : HasQuotientHeightMoments μ h.val.val) :
    meromorphicOrderAt (globalRankinSelberg Φ 1
      (GlobalRapidInput.ofCusp μ _ (heightMoments_detTwist η f hf))
      (GlobalRapidInput.ofCusp μ h hh)) 1 = (-1 : ℤ) ↔
      vecFourier (Fin n) K Φ 0 ≠ 0 ∧ ⟪cuspToL2 μ h, cuspToL2 μ (squareCuspDetTwist η f)⟫_ℂ ≠ 0 :=
  cuspPair_simplePole_iff hn hΦ _ _ _ _

end TruthMines.Core.NumberTheory.Automorphic.Global
