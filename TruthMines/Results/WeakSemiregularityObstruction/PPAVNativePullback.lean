module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAntiCoordinates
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





section NativePullback

variable {g h : ℕ}

/-- Actual pullback of a matrix alternating covector, including both its
base point and all of its tangent slots. The complex-linearity of the
geometric map is essential for commuting with the Dolbeault differential. -/
private def ttPull {m n k : ℕ} (T : AbelianCover g→L[ℂ]AbelianCover h)
    (F : ttForm h m n k) : ttForm g m n k :=
  fun y a b=>(F (T y) a b).compContinuousLinearMap (T.restrictScalars ℝ)

private theorem ttPull_eval {m n k : ℕ} (T : AbelianCover g→L[ℂ]AbelianCover h)
    (F : ttForm h m n k) (y : AbelianCover g) (v : Fin k→AbelianCover g) :
    ttEval (ttPull T F) y v=ttEval F (T y) (T ∘ v) := rfl

private theorem ttPull_smooth {m n k : ℕ} (T : AbelianCover g→L[ℂ]AbelianCover h)
    (F : ttForm h m n k) (hF : ∀ a b,ContDiff ℝ ∞ (fun y=>F y a b)) (a : Fin m) (b : Fin n) :
    ContDiff ℝ ∞ (fun y=>ttPull T F y a b) := by
  let C : Alt k (AbelianCover h)→L[ℝ] Alt k (AbelianCover g) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (T.restrictScalars ℝ)
  change ContDiff ℝ ∞ (fun y=>C (F (T y) a b))
  exact C.contDiff.comp ((hF a b).comp (T.restrictScalars ℝ).contDiff)

private theorem ttPull_pure {m n k : ℕ} (T : AbelianCover g→L[ℂ]AbelianCover h)
    (F : ttForm h m n k) (hF : ttPure F) : ttPure (ttPull T F) := by
  intro y a b
  apply (hodgeWeight_iff_rotationCharacter _ 0).2
  intro v t
  change F (T y) a b (T ∘ rotateSlots v t)=
    Complex.exp (t • weight k 0)*F (T y) a b (T ∘ v)
  have hrotate : T ∘ rotateSlots v t=rotateSlots (T ∘ v) t := by
    funext i
    change T (Complex.exp (t • Complex.I) • v i)=Complex.exp (t • Complex.I) • T (v i)
    exact map_smul T _ _
  rw [hrotate]
  exact (hodgeWeight_iff_rotationCharacter _ 0).1 (hF (T y) a b) (T ∘ v) t

private theorem ttPull_cov_D {k : ℕ} (T : AbelianCover g→L[ℂ]AbelianCover h)
    (F : AbelianCover h→Alt k (AbelianCover h)) (y : AbelianCover g)
    (hF : DifferentiableAt ℝ F (T y)) :
    chartDbar (fun z=>(F (T z)).compContinuousLinearMap (T.restrictScalars ℝ)) y =
      (chartDbar F (T y)).compContinuousLinearMap (T.restrictScalars ℝ) := by
  let C := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι:=Fin k) (F:=ℂ) (T.restrictScalars ℝ)
  have hD : fderiv ℝ (fun z=>(F (T z)).compContinuousLinearMap (T.restrictScalars ℝ)) y =
      C.comp ((fderiv ℝ F (T y)).comp (T.restrictScalars ℝ)) :=
    (C.hasFDerivAt.comp y (hF.hasFDerivAt.comp y (T.restrictScalars ℝ).hasFDerivAt)).fderiv
  ext v
  unfold chartDbar
  rw [hD,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [DerivativeTypes.minusPart,smul_apply,add_apply,ContinuousLinearMap.comp_apply,
    Slots.J_apply,ContinuousLinearMap.coe_restrictScalars',map_smul,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply,C,ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

private theorem ttPull_D {m n k : ℕ} (T : AbelianCover g→L[ℂ]AbelianCover h)
    (F : ttForm h m n k) (hF : ∀ a b,ContDiff ℝ ∞ (fun y=>F y a b)) :
    ttD (ttPull T F)=ttPull T (ttD F) := by
  funext y a b
  change chartDbar (fun z=>(F (T z) a b).compContinuousLinearMap (T.restrictScalars ℝ)) y =
    (chartDbar (fun z=>F z a b) (T y)).compContinuousLinearMap (T.restrictScalars ℝ)
  exact ttPull_cov_D T (fun z=>F z a b) y ((hF a b).differentiable (by simp) _)

private theorem ttPull_left {m n p k : ℕ} (T : AbelianCover g→L[ℂ]AbelianCover h)
    (A : AbelianCover h→Matrix (Fin m) (Fin n) ℂ) (F : ttForm h n p k) :
    ttPull T (ttLeft A F)=ttLeft (A ∘ T) (ttPull T F) := by
  apply ttForm_ext
  intro y v
  rw [ttPull_eval,ttEval_left,ttEval_left,ttPull_eval]
  rfl

private theorem ttPull_right {m n p k : ℕ} (T : AbelianCover g→L[ℂ]AbelianCover h)
    (F : ttForm h m n k) (A : AbelianCover h→Matrix (Fin n) (Fin p) ℂ) :
    ttPull T (ttRight F A)=ttRight (ttPull T F) (A ∘ T) := by
  apply ttForm_ext
  intro y v
  rw [ttPull_eval,ttEval_right,ttEval_right,ttPull_eval]
  rfl

private def ttPullLM (m n k : ℕ) (T : AbelianCover g→L[ℂ]AbelianCover h) :
    ttForm h m n k→ₗ[ℂ]ttForm g m n k where
  toFun := ttPull T
  map_add' F H := by apply ttForm_ext; intro y v; simp only [ttPull_eval,ttEval_add]
  map_smul' c F := by apply ttForm_ext; intro y v; simp only [RingHom.id_apply,ttPull_eval,ttEval_smul]

private theorem ttPull_comp {h' m n k : ℕ} (T : AbelianCover g→L[ℂ]AbelianCover h)
    (S : AbelianCover h→L[ℂ]AbelianCover h') (F : ttForm h' m n k) :
    ttPull T (ttPull S F)=ttPull (S.comp T) F := by
  apply ttForm_ext
  intro y v
  rw [ttPull_eval,ttPull_eval,ttPull_eval]
  rfl

private theorem ttPull_split {g m n k : ℕ} (hg : 3≤g) (F : ttForm 3 m n k) :
    ttPull (ppavSlicePad g) (ttPull (ppavCoverProj g hg) F)=F := by
  apply ttForm_ext
  intro y v
  rw [ttPull_eval,ttPull_eval,ppavCoverProj_comp_slicePad]
  have hv : ppavCoverProj g hg ∘ ppavSlicePad g ∘ v=v := by
    funext i
    exact ppavCoverProj_comp_slicePad hg (v i)
  rw [hv]

section CentralBundle
variable {g : ℕ} (hg : 3≤g)
local notation "A₃" => ppavCocycle10 (g:=3) le_rfl
local notation "B₃" => ppavCocycle6 (g:=3) le_rfl
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local notation "pr" => ppavCoverProj g hg
local notation "pad" => ppavSlicePad g
local notation "L₃" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)

private def ttPadLattice (l : L₃) : L₀ := ⟨pad l.val,ppavSlicePad_mem_L0 hg l.property⟩

private theorem ttProjLattice_pad (l : L₃) : ppavProjL0 hg (ttPadLattice hg l)=l :=
  Subtype.ext (ppavCoverProj_comp_slicePad hg l.val)

private theorem ttPull_cocycleA (l : L₀) (y : AbelianCover g) :
    (ppavCocycle10 hg).J l y=(ppavCocycle10 (g:=3) le_rfl).J (ppavProjL0 hg l) (pr y) := by
  have hl : ppavProjL0 (g:=3) le_rfl (ppavProjL0 hg l)=ppavProjL0 hg l :=
    Subtype.ext (d5CoverProj_three _)
  simp only [ppavCocycle10,hl,d5CoverProj_three]

private theorem ttPull_cocycleB (l : L₀) (y : AbelianCover g) :
    (ppavCocycle6 hg).J l y=(ppavCocycle6 (g:=3) le_rfl).J (ppavProjL0 hg l) (pr y) := by
  have hl : ppavProjL0 (g:=3) le_rfl (ppavProjL0 hg l)=ppavProjL0 hg l :=
    Subtype.ext (d5CoverProj_three _)
  simp only [ppavCocycle6,hl,d5CoverProj_three]

private theorem ttPull_deck {m n k : ℕ} (Jm : L₀→AbelianCover g→Matrix (Fin m) (Fin m) ℂ)
    (Jn : L₀→AbelianCover g→Matrix (Fin n) (Fin n) ℂ)
    (Km : L₃→AbelianCover 3→Matrix (Fin m) (Fin m) ℂ)
    (Kn : L₃→AbelianCover 3→Matrix (Fin n) (Fin n) ℂ)
    (hm : ∀ l y,Jm l y=Km (ppavProjL0 hg l) (pr y))
    (hn : ∀ l y,Jn l y=Kn (ppavProjL0 hg l) (pr y))
    (F : ttForm 3 m n k) (hF : ttDeck Km Kn F) : ttDeck Jm Jn (ttPull pr F) := by
  intro y l v
  rw [ttPull_eval,ttPull_eval,hm,hn,map_add]
  exact hF (pr y) (ppavProjL0 hg l) (pr ∘ v)

private theorem ttRestrict_deck {m n k : ℕ} (Jm : L₀→AbelianCover g→Matrix (Fin m) (Fin m) ℂ)
    (Jn : L₀→AbelianCover g→Matrix (Fin n) (Fin n) ℂ)
    (Km : L₃→AbelianCover 3→Matrix (Fin m) (Fin m) ℂ)
    (Kn : L₃→AbelianCover 3→Matrix (Fin n) (Fin n) ℂ)
    (hm : ∀ l y,Jm l y=Km (ppavProjL0 hg l) (pr y))
    (hn : ∀ l y,Jn l y=Kn (ppavProjL0 hg l) (pr y))
    (F : ttForm g m n k) (hF : ttDeck Jm Jn F) : ttDeck Km Kn (ttPull pad F) := by
  intro y l v
  have h := hF (pad y) (ttPadLattice hg l) (pad ∘ v)
  rw [hm,hn,ttProjLattice_pad,ppavCoverProj_comp_slicePad] at h
  simpa only [ttPull_eval,map_add,ttPadLattice] using h

private theorem ttPull_good {m n k : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (C₃ : HolomorphicCocycle L₃ (Fin m))
    (D₃ : HolomorphicCocycle L₃ (Fin n))
    (hc : ∀ l y,C.J l y=C₃.J (ppavProjL0 hg l) (pr y))
    (hd : ∀ l y,D.J l y=D₃.J (ppavProjL0 hg l) (pr y))
    (F : ttSections C₃ D₃ k) : ttGood C D (ttPull pr F.val) :=
  ⟨ttPull_smooth pr F.val F.property.1,ttPull_pure pr F.val F.property.2.1,
    ttPull_deck hg _ _ _ _ hc hd F.val F.property.2.2⟩

private theorem ttRestrict_good {m n k : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (C₃ : HolomorphicCocycle L₃ (Fin m))
    (D₃ : HolomorphicCocycle L₃ (Fin n))
    (hc : ∀ l y,C.J l y=C₃.J (ppavProjL0 hg l) (pr y))
    (hd : ∀ l y,D.J l y=D₃.J (ppavProjL0 hg l) (pr y))
    (F : ttSections C D k) : ttGood C₃ D₃ (ttPull pad F.val) :=
  ⟨ttPull_smooth pad F.val F.property.1,ttPull_pure pad F.val F.property.2.1,
    ttRestrict_deck hg _ _ _ _ hc hd F.val F.property.2.2⟩

end CentralBundle
end NativePullback

end
end TruthMines.Results.WeakSemiregularityObstruction
