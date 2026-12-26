/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StagePair
import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm.BlockQuotient

/-! # Descent of mirabolic-invariant parameter families to the true Whittaker quotient

All translations in the successive compact column averages and
rational coset sums preserve the last row. Thus the two genuine cusp
functions can depend on that row: the existing fixed-parameter
Parseval identity applies at every point without differentiating or
approximating the cusp family.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix Set NumberField _root_.MeasureTheory _root_.MeasureTheory.Measure Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open scoped Classical ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {n r : ℕ} {K : Type*} [Field K] [NumberField K]
local notation "G" => normOneGL n K

variable {X : Type*} [TopologicalSpace X]
variable (j : normOneGL n K→X)
variable (φ ψ : X→AdelicGL n K→ℂ)
variable (w : normOneGL n K→ℂ)
local notation "pair" => fun r g=>whittakerPairStage r (φ (j g)) (ψ (j g)) w g
local notation "diag" => fun φ r g=>whittakerPairStageDiagonal r (φ (j g)) w g

variable (hj : Continuous j)
variable (hjI : ∀ u : normOneGL n K,u.val∈mirabolicSubgroup n (Adele K)→∀ g,j (u*g)=j g)
variable (hφc : Continuous (Function.uncurry φ)) (hψc : Continuous (Function.uncurry ψ))
variable (hφ : ∀ x,IsCuspidalAutomorphicFunction (φ x))
variable (hψ : ∀ x,IsCuspidalAutomorphicFunction (ψ x))
variable (hwc : Continuous w)
variable (hw : ∀ u : normOneGL n K,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)

include hjI hφ hψ hw in
private theorem familyPair_one_radical_invariant (u : adelicUnipotentNormOne n K) (g : G) :
    pair 1 (u.val*g)=pair 1 g := by
  have he : adelicUnipotentNormOne n K=(radicalNormOne (K:=K) (afterColumns n 1)).range := by
    rw [afterColumns_one]
  let v : (radicalNormOne (K:=K) (afterColumns n 1)).range := ⟨u.val,he ▸ u.property⟩
  dsimp only
  rw [hjI _ (mem_mirabolic_radicalNormOne 1 v) g]
  exact whittakerPairStage_one_radical_invariant (hφ (j g)).left_invariant
    (hψ (j g)).left_invariant hw u g

include hj hjI hφc hψc hφ hψ hwc hw in
/-- The parameterized first stage descends through the same genuine
Weil quotient as the ordinary Whittaker pair. -/
theorem whittakerFamilyPair_one_to_adelicQuotient (hn : 1≤n)
    (μ : Measure G) [μ.IsHaarMeasure] :
    (∫ g in exactDomain (rationalWhittakerNormOne (K:=K) hn),pair 1 g ∂μ)=
      ∫ q : G⧸adelicUnipotentNormOne n K,
        (globalWhittakerCoeff (φ (j q.out⁻¹)) q.out⁻¹.val*
          starRingEnd ℂ (globalWhittakerCoeff (ψ (j q.out⁻¹)) q.out⁻¹.val))*w q.out⁻¹
        ∂unipotentQuotientMeasure μ := by
  let H:=adelicUnipotentNormOne n K
  let F:=pair 1
  have hF : Measurable F := (continuous_whittakerFamilyPair j φ ψ w hj hφc hψc hwc _).measurable
  have hInv (u : H) (g : G) : F (u.val*g)=F g :=
    familyPair_one_radical_invariant j φ ψ w hjI hφ hψ hw u g
  calc
    _ = ∫ q,descend H F hInv q ∂unipotentQuotientMeasure μ := by
      rw [←map_whittakerStageOne_quotient hn μ,
        integral_map (measurable_inverseCoset H).aemeasurable
          (measurable_descend H hF hInv).aestronglyMeasurable]
      simp only [descend_inverseCoset]
      rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with q
      conv_lhs => rw [←inverseCoset_out_inv H q,descend_inverseCoset]
      simp only [F,whittakerPairStage,columnWhittakerPeriod_one]

include hj hjI hφc hφ hwc hw in
theorem whittakerFamilyDiag_one_to_adelicQuotient (hn : 1≤n)
    (μ : Measure G) [μ.IsHaarMeasure] :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) hn),diag φ 1 g ∂μ)=
      ∫⁻ q : G⧸adelicUnipotentNormOne n K,
        ENNReal.ofReal (‖globalWhittakerCoeff (φ (j q.out⁻¹)) q.out⁻¹.val‖^2*‖w q.out⁻¹‖)
        ∂unipotentQuotientMeasure μ := by
  let H:=adelicUnipotentNormOne n K
  let F:=diag φ 1
  have hF : Measurable F := measurable_whittakerFamilyDiag j φ w hj hφc hwc _
  have hInv (u : H) (g : G) : F (u.val*g)=F g := by
    simp only [F,←whittakerPairStage_diag_enorm,
      familyPair_one_radical_invariant j φ φ w hjI hφ hφ hw u g]
  calc
    _ = ∫⁻ q,descend H F hInv q ∂unipotentQuotientMeasure μ := by
      rw [←map_whittakerStageOne_quotient hn μ,
        lintegral_map (measurable_descend H hF hInv) (measurable_inverseCoset H)]
      simp only [descend_inverseCoset]
      rfl
    _ = _ := by
      apply lintegral_congr
      intro q
      conv_lhs => rw [←inverseCoset_out_inv H q,descend_inverseCoset]
      simp only [F,whittakerPairStageDiagonal,whittakerPairStageDiagonalReal,columnWhittakerPeriod_one]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
