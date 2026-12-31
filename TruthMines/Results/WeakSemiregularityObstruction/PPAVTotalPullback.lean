module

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




section TotalPullback

variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "L₃" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local notation "A₃" => ppavCocycle10 (g:=3) le_rfl
local notation "B₃" => ppavCocycle6 (g:=3) le_rfl
local notation "pr" => ppavCoverProj g hg
local notation "pad" => ppavSlicePad g
local notation "δ" => ttDifferential

private def ttPullSections {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (C₃ : HolomorphicCocycle L₃ (Fin m))
    (D₃ : HolomorphicCocycle L₃ (Fin n))
    (hc : ∀ l y,C.J l y=C₃.J (ppavProjL0 hg l) (pr y))
    (hd : ∀ l y,D.J l y=D₃.J (ppavProjL0 hg l) (pr y)) (k : ℕ) :
    ttSections C₃ D₃ k→ₗ[ℂ]ttSections C D k :=
  ((ttPullLM m n k pr).comp (ttSections C₃ D₃ k).subtype).codRestrict _
    (ttPull_good hg C D C₃ D₃ hc hd)

private def ttRestrictSections {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (C₃ : HolomorphicCocycle L₃ (Fin m))
    (D₃ : HolomorphicCocycle L₃ (Fin n))
    (hc : ∀ l y,C.J l y=C₃.J (ppavProjL0 hg l) (pr y))
    (hd : ∀ l y,D.J l y=D₃.J (ppavProjL0 hg l) (pr y)) (k : ℕ) :
    ttSections C D k→ₗ[ℂ]ttSections C₃ D₃ k :=
  ((ttPullLM m n k pad).comp (ttSections C D k).subtype).codRestrict _
    (ttRestrict_good hg C D C₃ D₃ hc hd)

private theorem ttPullSections_D {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (C₃ : HolomorphicCocycle L₃ (Fin m))
    (D₃ : HolomorphicCocycle L₃ (Fin n))
    (hc : ∀ l y,C.J l y=C₃.J (ppavProjL0 hg l) (pr y))
    (hd : ∀ l y,D.J l y=D₃.J (ppavProjL0 hg l) (pr y)) (k : ℕ) (F : ttSections C₃ D₃ k) :
    δ C D k (ttPullSections hg C D C₃ D₃ hc hd k F)=
      ttPullSections hg C D C₃ D₃ hc hd (k+1) (δ C₃ D₃ k F) := by
  apply Subtype.ext
  exact ttPull_D pr F.val F.property.1

private theorem ttRestrictSections_D {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (C₃ : HolomorphicCocycle L₃ (Fin m))
    (D₃ : HolomorphicCocycle L₃ (Fin n))
    (hc : ∀ l y,C.J l y=C₃.J (ppavProjL0 hg l) (pr y))
    (hd : ∀ l y,D.J l y=D₃.J (ppavProjL0 hg l) (pr y)) (k : ℕ) (F : ttSections C D k) :
    δ C₃ D₃ k (ttRestrictSections hg C D C₃ D₃ hc hd k F)=
      ttRestrictSections hg C D C₃ D₃ hc hd (k+1) (δ C D k F) := by
  apply Subtype.ext
  exact ttPull_D pad F.val F.property.1

private theorem ttG_pull : ttG hg=ttG (g:=3) le_rfl ∘ pr := by
  funext y
  simp only [ttG,Function.comp_apply,d5CoverProj_three]
private theorem ttR_pull : ttR hg=ttR (g:=3) le_rfl ∘ pr := by
  funext y
  simp only [ttR,Function.comp_apply,d5CoverProj_three]
private theorem ttP_pull : ttP hg=ttP (g:=3) le_rfl ∘ pr := by
  funext y
  simp only [ttP,Function.comp_apply,d5CoverProj_three]
private theorem ttG_restrict : ttG hg ∘ pad=ttG (g:=3) le_rfl := by
  funext y
  simp only [ttG,Function.comp_apply,d5CoverProj_three,ppavCoverProj_comp_slicePad]
private theorem ttR_restrict : ttR hg ∘ pad=ttR (g:=3) le_rfl := by
  funext y
  simp only [ttR,Function.comp_apply,d5CoverProj_three,ppavCoverProj_comp_slicePad]
private theorem ttP_restrict : ttP hg ∘ pad=ttP (g:=3) le_rfl := by
  funext y
  simp only [ttP,Function.comp_apply,d5CoverProj_three,ppavCoverProj_comp_slicePad]

private abbrev ttPullAA (k : ℕ) := ttPullSections hg A A A₃ A₃ (ttPull_cocycleA hg) (ttPull_cocycleA hg) k
private abbrev ttPullAB (k : ℕ) := ttPullSections hg A B A₃ B₃ (ttPull_cocycleA hg) (ttPull_cocycleB hg) k
private abbrev ttPullBA (k : ℕ) := ttPullSections hg B A B₃ A₃ (ttPull_cocycleB hg) (ttPull_cocycleA hg) k
private abbrev ttPullBB (k : ℕ) := ttPullSections hg B B B₃ B₃ (ttPull_cocycleB hg) (ttPull_cocycleB hg) k
private abbrev ttRestrictAA (k : ℕ) := ttRestrictSections hg A A A₃ A₃ (ttPull_cocycleA hg) (ttPull_cocycleA hg) k
private abbrev ttRestrictAB (k : ℕ) := ttRestrictSections hg A B A₃ B₃ (ttPull_cocycleA hg) (ttPull_cocycleB hg) k
private abbrev ttRestrictBA (k : ℕ) := ttRestrictSections hg B A B₃ A₃ (ttPull_cocycleB hg) (ttPull_cocycleA hg) k
private abbrev ttRestrictBB (k : ℕ) := ttRestrictSections hg B B B₃ B₃ (ttPull_cocycleB hg) (ttPull_cocycleB hg) k

private def ttPullTotal (n : ℕ) : ttTotal (g:=3) le_rfl n→ₗ[ℂ]ttTotal hg n :=
  ((ttPullAB hg (n+2)).comp (LinearMap.fst ℂ _ _)).prod
    (((ttPullAA hg (n+1)).comp ((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _))).prod
      (((ttPullBB hg (n+1)).comp ((LinearMap.fst ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _)))).prod
        ((ttPullBA hg n).comp ((LinearMap.snd ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _))))))

private def ttRestrictTotal (n : ℕ) : ttTotal hg n→ₗ[ℂ]ttTotal (g:=3) le_rfl n :=
  ((ttRestrictAB hg (n+2)).comp (LinearMap.fst ℂ _ _)).prod
    (((ttRestrictAA hg (n+1)).comp ((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _))).prod
      (((ttRestrictBB hg (n+1)).comp ((LinearMap.fst ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _)))).prod
        ((ttRestrictBA hg n).comp ((LinearMap.snd ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _))))))

private theorem ttPullTotal_D (n : ℕ) (F : ttTotal (g:=3) le_rfl n) :
    ttTotalD hg n (ttPullTotal hg n F)=ttPullTotal hg (n+1) (ttTotalD (g:=3) le_rfl n F) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact ttPullSections_D hg A B A₃ B₃ (ttPull_cocycleA hg) (ttPull_cocycleB hg) _ _
  · change δ A A (n+1) (ttPullAA hg _ F.2.1)+ttSign (n+2) • ttAG hg A _ (ttPullAB hg _ F.1)=
      ttPullAA hg _ (δ A₃ A₃ (n+1) F.2.1+ttSign (n+2) • ttAG (g:=3) le_rfl A₃ _ F.1)
    rw [ttPullSections_D,map_add,map_smul]
    congr 2
  · change δ B B (n+1) (ttPullBB hg _ F.2.2.1)+ttSign (n+2) • ttGA hg B _ (ttPullAB hg _ F.1)=
      ttPullBB hg _ (δ B₃ B₃ (n+1) F.2.2.1+ttSign (n+2) • ttGA (g:=3) le_rfl B₃ _ F.1)
    rw [ttPullSections_D,map_add,map_smul]
    congr 2
  · change δ B A n (ttPullBA hg _ F.2.2.2)+ttSign (n+1) •
      (ttGA hg A _ (ttPullAA hg _ F.2.1)-ttAG hg B _ (ttPullBB hg _ F.2.2.1))=
      ttPullBA hg _ (δ B₃ A₃ n F.2.2.2+ttSign (n+1) •
        (ttGA (g:=3) le_rfl A₃ _ F.2.1-ttAG (g:=3) le_rfl B₃ _ F.2.2.1))
    rw [ttPullSections_D,map_add,map_smul]
    congr 2


private theorem ttRestrictTotal_D (n : ℕ) (F : ttTotal hg n) :
    ttTotalD (g:=3) le_rfl n (ttRestrictTotal hg n F)=ttRestrictTotal hg (n+1) (ttTotalD hg n F) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact ttRestrictSections_D hg A B A₃ B₃ (ttPull_cocycleA hg) (ttPull_cocycleB hg) _ _
  · change δ A₃ A₃ (n+1) (ttRestrictAA hg _ F.2.1)+ttSign (n+2) • ttAG (g:=3) le_rfl A₃ _ (ttRestrictAB hg _ F.1)=
      ttRestrictAA hg _ (δ A A (n+1) F.2.1+ttSign (n+2) • ttAG hg A _ F.1)
    rw [ttRestrictSections_D,map_add,map_smul]
    congr 2
  · change δ B₃ B₃ (n+1) (ttRestrictBB hg _ F.2.2.1)+ttSign (n+2) • ttGA (g:=3) le_rfl B₃ _ (ttRestrictAB hg _ F.1)=
      ttRestrictBB hg _ (δ B B (n+1) F.2.2.1+ttSign (n+2) • ttGA hg B _ F.1)
    rw [ttRestrictSections_D,map_add,map_smul]
    congr 2
  · change δ B₃ A₃ n (ttRestrictBA hg _ F.2.2.2)+ttSign (n+1) •
      (ttGA (g:=3) le_rfl A₃ _ (ttRestrictAA hg _ F.2.1)-ttAG (g:=3) le_rfl B₃ _ (ttRestrictBB hg _ F.2.2.1))=
      ttRestrictBA hg _ (δ B A n F.2.2.2+ttSign (n+1) • (ttGA hg A _ F.2.1-ttAG hg B _ F.2.2.1))
    rw [ttRestrictSections_D,map_add,map_smul]
    congr 2


private theorem ttRestrictTotal_pull (n : ℕ) (F : ttTotal (g:=3) le_rfl n) :
    ttRestrictTotal hg n (ttPullTotal hg n F)=F := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> apply Subtype.ext <;> exact ttPull_split hg _

private theorem ttPullTotal_closed (F : ttTotal (g:=3) le_rfl 1)
    (hF : ttTotalD (g:=3) le_rfl 1 F=0) : ttTotalD hg 1 (ttPullTotal hg 1 F)=0 := by
  rw [ttPullTotal_D,hF,map_zero]

private theorem ttPullTotal_detect_boundary (F : ttTotal (g:=3) le_rfl 1)
    (u : ttTotal hg 0) (hu : ttTotalD hg 0 u=ttPullTotal hg 1 F) :
    ∃ v : ttTotal (g:=3) le_rfl 0, ttTotalD (g:=3) le_rfl 0 v=F := by
  refine ⟨ttRestrictTotal hg 0 u,?_⟩
  rw [ttRestrictTotal_D,hu,ttRestrictTotal_pull]

end TotalPullback

end
end TruthMines.Results.WeakSemiregularityObstruction
