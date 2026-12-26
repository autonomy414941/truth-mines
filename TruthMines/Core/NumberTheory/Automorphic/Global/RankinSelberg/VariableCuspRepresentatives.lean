/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableCuspTestFamily

/-! # Joint continuity of genuine variable vector tests and quotient invariance -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
open scoped ContDiff FourierTransform SchwartzMap
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "NormOneG" => normOneGL (n+1) K
local notation "Rows" => ArchVector (Fin (n+1)) K
local notation "Values" => lp (fun _ : normOneGL (n+1) K=>ℂ) ∞
local notation "H" => multiplicativeQuotientHeight

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle)
variable (S : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
local notation "B" => boundedConstituent χ μ S
local notation "R" => ArchMatrixAlgebra (n+1) K
local instance : NormedAddCommGroup (boundedCusp (n+1) K) := (boundedCusp (n+1) K).normedAddCommGroup
local instance : NormedAddCommGroup B := (boundedConstituent χ μ S).normedAddCommGroup
local instance : NormedSpace ℂ B := (boundedConstituent χ μ S).normedSpace

/-- The genuine compactly cut translated cusp representative is a
continuous family in the supremum norm, and belongs to the same
Petersson constituent at every row. -/
def compactArchCuspFamily (φ : Rows→ℂ) (f : B) (x : Rows) : B :=
  φ x • boundedArchAction μ χ S hS (archMirabolicRowSection x)⁻¹ f

set_option maxHeartbeats 500000 in
theorem continuous_compactArchCuspFamily (φ : Rows→ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hφo : tsupport φ⊆archMirabolicRowDomain) (f : B) :
    Continuous (compactArchCuspFamily μ χ S hS φ f) := by
  let o : Set Rows := archMirabolicRowDomain
  have hrow : ContinuousOn (fun x : Rows=>(archMirabolicRowSection x)⁻¹) o :=
    (show IsOpenEmbedding (Units.val : Rˣ→R) from Units.isOpenEmbedding_val).isEmbedding.continuousOn_iff.mpr
      contDiffOn_archMirabolicRowSection_inv_val.continuousOn
  have hc : ContinuousOn (compactArchCuspFamily μ χ S hS φ f) o :=
    hφ.continuous.continuousOn.smul
      ((boundedArchAction_continuous μ χ S hS f).comp_continuousOn hrow)
  have hz : ContinuousOn (compactArchCuspFamily μ χ S hS φ f) (tsupport φ)ᶜ :=
    continuousOn_const.congr (fun x hx=>by
      unfold compactArchCuspFamily
      rw [image_eq_zero_of_notMem_tsupport hx,zero_smul])
  have hu : o∪(tsupport φ)ᶜ=Set.univ := Set.eq_univ_of_forall fun x=>by
    by_cases hx : x∈tsupport φ
    · exact Or.inl (hφo hx)
    · exact Or.inr hx
  rw [←continuousOn_univ,←hu]
  exact hc.union_of_isOpen hz isOpen_archMirabolicRowDomain (isClosed_closure : IsClosed (tsupport φ)).isOpen_compl

theorem continuous_compactArchCuspFamily_eval (φ : Rows→ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hφo : tsupport φ⊆archMirabolicRowDomain) (f : B) :
    Continuous (fun p : Rows×AdelicGL (n+1) K=>
      (compactArchCuspFamily μ χ S hS φ f p.1).val.val p.2) :=
  ((continuous_subtype_val.comp (continuous_subtype_val.comp
    ((continuous_compactArchCuspFamily μ χ S hS φ hφ hφo f).comp continuous_fst))).eval
      continuous_snd)

theorem compactArchCuspFamily_isCuspidal (φ : Rows→ℂ) (f : B) (x : Rows) :
    IsCuspidalAutomorphicFunction (compactArchCuspFamily μ χ S hS φ f x).val.val :=
  (compactArchCuspFamily μ χ S hS φ f x).val.property

theorem compactArchCuspFamily_eval (φ : Rows→ℂ) (f : B) (x : Rows) (g : AdelicGL (n+1) K) :
    (compactArchCuspFamily μ χ S hS φ f x).val.val g=
      φ x*f.val.val (g*archUnitEmbed (archMirabolicRowSection x)⁻¹) := by
  change φ x * (boundedCuspRightAction (n+1) K
    (archUnitEmbed (archMirabolicRowSection x)⁻¹) f.val).val g=_
  rw [boundedCuspRightAction_apply]

theorem compactArchCuspFamily_whittaker (φ : Rows→ℂ) (f : B) (x : Rows) (g : AdelicGL (n+1) K) :
    globalWhittakerCoeff (compactArchCuspFamily μ χ S hS φ f x).val.val g=
      φ x*globalWhittakerCoeff f.val.val (g*archUnitEmbed (archMirabolicRowSection x)⁻¹) := by
  change boundedWhittakerAt μ χ S g (φ x • boundedArchAction μ χ S hS
    (archMirabolicRowSection x)⁻¹ f)=_
  rw [map_smul,smul_eq_mul]
  exact congrArg (fun z=>φ x*z) (boundedWhittakerAt_translate μ χ S hS g _ f)

end TruthMines.Core.NumberTheory.Automorphic.Global
end
