/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.FullGroupCutoff
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.IntrinsicWhittakerEuler

/-! # Local zeta integral on the normalized Weil cutoff -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Topology _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.Weil
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Gv" => FinitePlaceGL (n+1) v

/-- The unramified zeta kernel, lifted using the exact same local Haar
cutoff as the global restricted-product measure. -/
def weightedLocalWhittakerKernel (W V : Gv→ℂ) (s : ℂ) (g : Gv) : ℂ :=
  (placeWeilCutoff (n+1) (.fin v) g).toReal •
    (W g * star (V g) * basicVec (Fin (n+1)) v (lastMatrixRow g) *
      (finitePlaceDetModule v g:ℂ)^s)

theorem weightedLocalWhittakerKernel_measurable {W V : Gv→ℂ}
    (hW : IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) W)
    (hV : IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) V)
    (s : ℂ) : Measurable (weightedLocalWhittakerKernel v W V s) := by
  let f := intrinsicEqualRankIntegrand v W (fun g=>star (V g)) s
  have hf := measurable_intrinsicEqualRankIntegrand v hW (intrinsicWhittaker_conj_standard v hV) s
  have he : weightedLocalWhittakerKernel v W V s =
      fun g=>(placeWeilCutoff (n+1) (.fin v) g).toReal • f (leftUnipotentProjection v g) := by
    funext g
    dsimp only [f]
    rw [intrinsicEqualRankIntegrand_projection v hW (intrinsicWhittaker_conj_standard v hV)]
    rfl
  rw [he]
  exact (measurable_placeWeilCutoff (n+1) (.fin v)).ennreal_toReal.smul
    (hf.comp (measurable_inverseCoset _))

/-- On the actual hyperspecial maximal compact the normalized
unramified kernel, including the cutoff, is one. -/
theorem weightedLocalWhittakerKernel_integralGroup {W V : Gv→ℂ}
    (hW : IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) W)
    (hV : IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) V)
    (hW1 : W 1=1) (hV1 : V 1=1)
    (hv : ∀ g∈placeGLSubgroup (n+1) (.fin v),placeWeilCutoff (n+1) (.fin v) g=1)
    (s : ℂ) {g : Gv} (hg : g∈finitePlaceIntegralSubgroup (n+1) v) :
    weightedLocalWhittakerKernel v W V s g=1 := by
  have hg' : g∈placeGLSubgroup (n+1) (.fin v) := by rw [placeGLSubgroup_fin]; exact hg
  have heW : W g=1 := by simpa [hW1] using hW.right ⟨g,hg⟩ 1
  have heV : V g=1 := by simpa [hV1] using hV.right ⟨g,hg⟩ 1
  have hr : lastMatrixRow g∈integerVec (Fin (n+1)) K (.fin v) := by
    apply (AddSubgroup.mem_pi _).mpr
    intro i _
    exact (Place.mem_subring_fin v _).mpr (finitePlaceIntegralEntryNorm v hg _ _)
  simp [weightedLocalWhittakerKernel,hv g hg',heW,heV,basicVec,indicator_of_mem hr,
    finitePlaceDetModule_eq_one_of_integral v hg]

attribute [local instance] placeGL_secondCountable placeGL_locallyCompact

/-- The integral of the actual local weighted kernel is the standard
normalized unramified zeta integral on the genuine unipotent quotient,
with no independent choice of measure. -/
theorem weightedLocalWhittakerKernel_integral {W V : Gv→ℂ}
    (hW : IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) W)
    (hV : IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) V)
    (hvol : (Place.fin v).dx (Place.fin v).subring=1) (s : ℂ) :
    (Integrable (weightedLocalWhittakerKernel v W V s) (finitePlaceSphericalHaar (n+1) v) ↔
      Integrable (intrinsicEqualRankIntegrand v W (fun g=>star (V g)) s)
        (leftUnipotentQuotientMeasure (n+1) v)) ∧
    (∫ g,weightedLocalWhittakerKernel v W V s g ∂finitePlaceSphericalHaar (n+1) v)=
      ∫ q,intrinsicEqualRankIntegrand v W (fun g=>star (V g)) s q
        ∂leftUnipotentQuotientMeasure (n+1) v := by
  let c := placeWeilCutoff (n+1) (.fin v)
  let f := intrinsicEqualRankIntegrand v W (fun g=>star (V g)) s
  have hf := measurable_intrinsicEqualRankIntegrand v hW (intrinsicWhittaker_conj_standard v hV) s
  have hg : weightedLocalWhittakerKernel v W V s =
      fun g=>(c g).toReal • f (leftUnipotentProjection v g) := by
    funext g
    dsimp only [f]
    rw [intrinsicEqualRankIntegrand_projection v hW (intrinsicWhittaker_conj_standard v hV)]
    rfl
  have hc1 (g : Gv) : (∫⁻ u : Gn.N (n+1) (Place.fin v).Completion,c (u.val*g)
        ∂finitePlaceUnipotentHaar (n+1) v)=1 := by
    rw [←placeUnipotentHaar_eq_finite v hvol]
    exact lintegral_placeWeilCutoff (n+1) (.fin v) g
  have hcut := quotientMeasureLCSC_cutoff_integral (Gn.N (n+1) (Place.fin v).Completion)
    (finitePlaceSphericalHaar (n+1) v) (finitePlaceUnipotentHaar (n+1) v) (finitePlaceUnipotent_isClosed v)
      (measurable_placeWeilCutoff (n+1) (.fin v)) (placeWeilCutoff_lt_top (n+1) (.fin v))
      hc1 f hf
  rw [←leftUnipotentQuotientMeasure_eq_generalWeil] at hcut
  rw [hg]
  exact ⟨hcut.1.symm,hcut.2.symm⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
