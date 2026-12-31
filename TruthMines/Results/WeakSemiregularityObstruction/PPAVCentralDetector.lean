module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCentralRawForms
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceDetectorLinear
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceIndependent48
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMiddleCohomology

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativePullback
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVChartConnection
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAtiyahProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAmbientAtiyah
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMatrixProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeExtComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceGluing
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceLocal
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernConnectionLocal

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRhamAveraging

import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false




section CentralDetector
local notation "PV" => AbelianCover 3
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "A" => ppavCocycle10 (g:=3) le_rfl
local notation "B" => ppavCocycle6 (g:=3) le_rfl
local notation "δ" => ttDifferential
local notation "Δ" => (-4*Complex.I:ℂ)
local notation "U" => Fin 48→ℂ

private def ttRawOf2LM (m n : ℕ) : (Fin 3→Fin 3→PV→Matrix (Fin m) (Fin n) ℂ)→ₗ[ℂ]ttRaw m n 2 where
  toFun := ttRawOf2
  map_add' F H := rfl
  map_smul' a F := rfl

variable {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

private def ttClosedFromRaw (C : HolomorphicCocycle L₀ (Fin m)) (E : HolomorphicCocycle L₀ (Fin n))
    (f : V→ₗ[ℂ](Fin 3→Fin 3→PV→Matrix (Fin m) (Fin n) ℂ))
    (hs : ∀ x a b i j,ContDiff ℝ ∞ (fun v=>f x a b v i j))
    (ha : ∀ x,ppavRawAlt2 (f x)) (hd : ∀ x,ttRawDeck C E (ttRawOf2 (f x)))
    (hc : ∀ x,ppavRawClosed2 (f x)) : V→ₗ[ℂ]ttHomClosed C E 1 := by
  let M := (ttRawRealizeLM m n 2).comp ((ttRawOf2LM m n).comp f)
  let T := M.codRestrict (ttSections C E 2)
    (fun x=>(ttRawSection2 C E (f x) (hs x) (ha x) (hd x)).property)
  exact T.codRestrict (ttHomClosed C E 1) (fun x=>
    ttRawSection2_closed C E (f x) (hs x) (ha x) (hd x) (hc x))

private theorem ttClosedFromRaw_extract (C : HolomorphicCocycle L₀ (Fin m)) (E : HolomorphicCocycle L₀ (Fin n))
    (f : V→ₗ[ℂ](Fin 3→Fin 3→PV→Matrix (Fin m) (Fin n) ℂ))
    (hs : ∀ x a b i j,ContDiff ℝ ∞ (fun v=>f x a b v i j))
    (ha : ∀ x,ppavRawAlt2 (f x)) (hd : ∀ x,ttRawDeck C E (ttRawOf2 (f x)))
    (hc : ∀ x,ppavRawClosed2 (f x)) (x : V) :
    ttRawExtract (ttClosedFromRaw C E f hs ha hd hc x).val.val=ttRawOf2 (f x) :=
  ttRawRealize_extract _ (ttRawOf2_alt _ (ha x))

private def ttDetectA : U→ₗ[ℂ]ttHomClosed A A 1 :=
  ttClosedFromRaw A A ppavDetectC_A_linear
    (fun c a b=>ppavDetectC_A_smooth c a b)
    (fun c=>⟨ppavDetectC_A_diag c,ppavDetectC_A_anti c⟩)
    (fun c=>(ttRawDeck_AA _).mpr (fun j=>ppavDetectC_A_deck c (j 0) (j 1)))
    ppavDetectC_A_closed

private def ttDetectB : U→ₗ[ℂ]ttHomClosed B B 1 :=
  ttClosedFromRaw B B ppavDetectC_B_linear
    (fun c a b=>ppavDetectC_B_smooth c a b)
    (fun c=>⟨ppavDetectC_B_diag c,ppavDetectC_B_anti c⟩)
    (fun c=>(ttRawDeck_BB _).mpr (fun j=>ppavDetectC_B_deck c (j 0) (j 1)))
    ppavDetectC_B_closed

private theorem ttDetectA_extract (c : U) :
    ttRawExtract (ttDetectA c).val.val=ttRawOf2 (ppavDetectC_A c) :=
  ttClosedFromRaw_extract A A _ _ _ _ _ c

private theorem ttDetectB_extract (c : U) :
    ttRawExtract (ttDetectB c).val.val=ttRawOf2 (ppavDetectC_B c) :=
  ttClosedFromRaw_extract B B _ _ _ _ _ c

private def ttDetectorMiddle : U→ₗ[ℂ]ttMiddleCycles (g:=3) le_rfl :=
  (Δ⁻¹ • ttDetectA).prod (Δ⁻¹ • ttDetectB)

private theorem ttDetectorMiddle_injective :
    Function.Injective ((ttMiddleClass (g:=3) le_rfl).comp ttDetectorMiddle) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  have hA : ttHomClass A A 1 (Δ⁻¹ • ttDetectA c)=0 := congrArg Prod.fst hc
  have hB : ttHomClass B B 1 (Δ⁻¹ • ttDetectB c)=0 := congrArg Prod.snd hc
  obtain ⟨u,hu⟩ := (ttHomClass_exact A A 1 _).mp hA
  obtain ⟨v,hv⟩ := (ttHomClass_exact B B 1 _).mp hB
  let WA := ttRawTo1 (ttRawExtract u.val)
  let WB := ttRawTo1 (ttRawExtract v.val)
  have hAs (a : Fin 3) : ppavMidSmooth (WA a) := ttRawExtract_smooth u.val u.property.1 ![a]
  have hBs (a : Fin 3) : ppavMidSmooth (WB a) := ttRawExtract_smooth v.val v.property.1 ![a]
  have hAe (a : Fin 3) : ppavDetectDeck ppavJE10 (WA a) :=
    (ttRawDeck_AA _).mp (ttRawExtract_deck A A u.val u.property.2.2) ![a]
  have hBe (a : Fin 3) : ppavDetectDeck (fun L _=>ppavJ6 L) (WB a) :=
    (ttRawDeck_BB _).mp (ttRawExtract_deck B B v.val v.property.2.2) ![a]
  have hAr := ttRawExtract_D_eq u.val u.property.1
  have hBr := ttRawExtract_D_eq v.val v.property.1
  have hu' : ttD u.val=Δ⁻¹ • (ttDetectA c).val.val := congrArg Subtype.val hu
  have hv' : ttD v.val=Δ⁻¹ • (ttDetectB c).val.val := congrArg Subtype.val hv
  have hΔ : Δ≠0 := by simp
  rw [hu',smul_smul,mul_inv_cancel₀ hΔ,one_smul,ttDetectA_extract] at hAr
  rw [hv',smul_smul,mul_inv_cancel₀ hΔ,one_smul,ttDetectB_extract] at hBr
  apply ppavDetect48_independent c WA WB hAs hAe hBs hBe
  · intro a b w
    have h := congrFun (congrFun hAr.symm (![a,b])) w
    rw [←ttRawOf1_to1 (ttRawExtract u.val),ttRawD_of1] at h
    exact h
  · intro a b w
    have h := congrFun (congrFun hBr.symm (![a,b])) w
    rw [←ttRawOf1_to1 (ttRawExtract v.val),ttRawD_of1] at h
    exact h

end CentralDetector
end
end TruthMines.Results.WeakSemiregularityObstruction
