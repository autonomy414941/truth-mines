module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativePullback
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeWedge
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




section BidegreePullback

private def ttBidegreePure {g m n k : ℕ} (p : ℕ) (F : ttForm g m n k) : Prop :=
  ∀ y a b,K (F y a b)=weight k p • F y a b

private theorem ttLeft_bidegree {g m n q k : ℕ} (p : ℕ)
    (M : AbelianCover g→Matrix (Fin m) (Fin n) ℂ) (F : ttForm g n q k)
    (hF : ttBidegreePure p F) : ttBidegreePure p (ttLeft M F) := by
  intro y a b
  simp only [ttLeft,map_sum,map_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hF y j b]
  exact smul_comm _ _ _

private theorem ttRight_bidegree {g m n q k : ℕ} (p : ℕ)
    (M : AbelianCover g→Matrix (Fin n) (Fin q) ℂ) (F : ttForm g m n k)
    (hF : ttBidegreePure p F) : ttBidegreePure p (ttRight F M) := by
  intro y a b
  simp only [ttRight,map_sum,map_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hF y a j]
  exact smul_comm _ _ _

private theorem ttPull_bidegree {g h m n k : ℕ} (p : ℕ) (T : AbelianCover g→L[ℂ]AbelianCover h)
    (F : ttForm h m n k) (hF : ttBidegreePure p F) : ttBidegreePure p (ttPull T F) := by
  intro y a b
  apply (hodgeWeight_iff_rotationCharacter _ p).2
  intro v t
  change F (T y) a b (T ∘ rotateSlots v t)=Complex.exp (t • weight k p)*F (T y) a b (T ∘ v)
  have he : T ∘ rotateSlots v t=rotateSlots (T ∘ v) t := by
    funext i
    change T (Complex.exp (t • Complex.I) • v i)=Complex.exp (t • Complex.I) • T (v i)
    exact map_smul T _ _
  rw [he]
  exact (hodgeWeight_iff_rotationCharacter _ p).1 (hF (T y) a b) (T ∘ v) t

variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "L₃" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "X" => ComplexTorus L₀
local notation "E" => ppavWitnessBundle g hg
local notation "E₃" => ppavWitnessBundle 3 le_rfl
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "A" => ppavCocycle10 hg
local notation "A₃" => ppavCocycle10 (g:=3) le_rfl
local notation "pr" => ppavCoverProj g hg
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0

private theorem ttLift_bidegree {k p : ℕ} {η : RawEndForm L₀ E k}
    (hη : rawEndSmoothPure L₀ E p η) : ttBidegreePure p (ttLift hg η) := by
  intro y a b
  exact ttRight_bidegree p (ttP hg) _ (ttRight_bidegree p (ttA hg (Q y)) _
    (ttLeft_bidegree p (ttB hg (Q y)) _ (fun z i j=>entryAlt_rawWeight L₀ E hη (Q y) i j z))) y a b

private theorem ttLift_smooth_bidegree {k p : ℕ} {η : RawEndForm L₀ E k}
    (hη : rawEndSmoothPure L₀ E p η) (a b : Fin 10) :
    ContDiff ℝ ∞ (fun y => ttLift hg η y a b) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let i := Q y
  let U := Q ⁻¹' ppavBaseSet hg i
  have hU : IsOpen U := (isOpen_ppavBaseSet hg i).preimage QuotientAddGroup.continuous_mk
  have hy : y ∈ U := self_mem_ppavBaseSet hg _
  have hA : ∀ a b, ContDiffOn ℝ ∞ (fun z=>ttA hg i z a b) U := by
    intro a b z hz
    exact ((ttA_holo hg i z hz a b).restrict_scalars ℝ).contDiffWithinAt
  have hB : ∀ a b, ContDiffOn ℝ ∞ (fun z=>ttB hg i z a b) U := by
    intro a b z hz
    exact ((ttB_holo hg i z hz a b).restrict_scalars ℝ).contDiffWithinAt
  have hP : ∀ a b, ContDiffOn ℝ ∞ (fun z=>ttP hg z a b) U :=
    fun a b => ((contDiff_ppavKerProj_entry a b).comp
      ((ppavCoverProj g hg).contDiff.restrict_scalars ℝ)).contDiffOn
  have h := ttRight_smoothOn (ttP hg) _ U hP
    (ttRight_smoothOn (ttA hg i) _ U hA
      (ttLeft_smoothOn (ttB hg i) _ U hB (show ttSmoothOn (ttNativeAt hg η i) U from hη.1 i)))
  apply ((h a b).contDiffAt (hU.mem_nhds hy)).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hy] with z hz
  rw [ttLift_local hg η i z hz]
  rfl

private theorem ttDescend_smoothPure_bidegree {k p : ℕ} (F : ttForm g 10 10 k)
    (hF : ttDeck (ppavCocycle10 hg).J (ppavCocycle10 hg).J F)
    (hker : ∀ y v, ttP hg y*ttEval F y v=ttEval F y v)
    (hs : ∀ a b, ContDiff ℝ ∞ (fun y=>F y a b))
    (hp : ttBidegreePure p F) : rawEndSmoothPure L₀ E p (ttDescend hg F) := by
  constructor
  · intro i a b
    let U := Q ⁻¹' ppavBaseSet hg i
    have hA : ∀ a b, ContDiffOn ℝ ∞ (fun z=>ttA hg i z a b) U := by
      intro a b z hz
      exact ((ttA_holo hg i z hz a b).restrict_scalars ℝ).contDiffWithinAt
    have hB : ∀ a b, ContDiffOn ℝ ∞ (fun z=>ttB hg i z a b) U := by
      intro a b z hz
      exact ((ttB_holo hg i z hz a b).restrict_scalars ℝ).contDiffWithinAt
    have h := ttRight_smoothOn (ttB hg i) _ U hB
      (ttLeft_smoothOn (ttA hg i) _ U hA (fun a b => (hs a b).contDiffOn))
    apply (h a b).congr
    intro y hy
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) (Alt k PV)=>M a b)
      (ttDescend_local hg F hF hker i y hy)
  · intro x v t
    let y := Quotient.out x
    have hy : Q y=x := Quotient.out_eq x
    have h := ttRight_bidegree p (ttB hg x) _ (ttLeft_bidegree p (ttA hg x) F hp)
    apply nativeEndMatrix_injective L₀ E (mem_baseSet_trivializationAt _ _ x)
    ext a b
    have h' := (hodgeWeight_iff_rotationCharacter _ p).1 (h y a b) v t
    have hcenter (u : Fin k → PV) :
        nativeEndMatrix L₀ E x x (ttDescend hg F x u) a b =
          ttRight (ttLeft (ttA hg x) F) (ttB hg x) y a b u := by
      have hc := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M a b)
        (ttDescend_center hg F x u)
      have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M a b)
        (ttEval_right (ttB hg x) (ttLeft (ttA hg x) F) y u)
      rw [ttEval_left] at he
      exact hc.trans he.symm
    rw [hcenter]
    have hsmul (c : ℂ) (T : E x →ₗ[ℂ] E x) :
        nativeEndMatrix L₀ E x x (c • T) a b =
          c * nativeEndMatrix L₀ E x x T a b := by
      simp only [nativeEndMatrix_apply L₀ E, trivEntryLM, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.smul_apply, _root_.map_smul, Pi.smul_apply,
        smul_eq_mul]
    rw [hsmul,hcenter]
    exact h'

private def ttNativePull {k : ℕ} (η : RawEndForm L₃ E₃ k) : RawEndForm L₀ E k :=
  ttDescend hg (ttPull pr (ttLift (g:=3) le_rfl η))

private theorem ttNativePull_deck {k : ℕ} (η : RawEndForm L₃ E₃ k) :
    ttDeck (ppavCocycle10 hg).J (ppavCocycle10 hg).J (ttPull pr (ttLift (g:=3) le_rfl η)) :=
  ttPull_deck hg _ _ _ _ (ttPull_cocycleA hg) (ttPull_cocycleA hg) _ (ttLift_deck (g:=3) le_rfl η)

private theorem ttNativePull_kernel {k : ℕ} (η : RawEndForm L₃ E₃ k) (y : PV) (v : Fin k→PV) :
    ttP hg y*ttEval (ttPull pr (ttLift (g:=3) le_rfl η)) y v=
      ttEval (ttPull pr (ttLift (g:=3) le_rfl η)) y v := by
  simp only [ttPull_eval]
  have h := (ttLift_kernel (g:=3) le_rfl η (pr y) (pr ∘ v)).1
  simpa only [ttP,d5CoverProj_three] using h

private theorem ttNativePull_right {k : ℕ} (η : RawEndForm L₃ E₃ k) (y : PV) (v : Fin k→PV) :
    ttEval (ttPull pr (ttLift (g:=3) le_rfl η)) y v*ttP hg y=
      ttEval (ttPull pr (ttLift (g:=3) le_rfl η)) y v := by
  simp only [ttPull_eval]
  have h := (ttLift_kernel (g:=3) le_rfl η (pr y) (pr ∘ v)).2
  simpa only [ttP,d5CoverProj_three] using h

private theorem ttNativePull_smoothPure {k p : ℕ} (η : RawEndForm L₃ E₃ k)
    (hη : rawEndSmoothPure L₃ E₃ p η) : rawEndSmoothPure L₀ E p (ttNativePull hg η) :=
  ttDescend_smoothPure_bidegree hg _ (ttNativePull_deck hg η) (ttNativePull_kernel hg η)
    (ttPull_smooth pr _ (ttLift_smooth_bidegree (g:=3) le_rfl hη))
    (ttPull_bidegree p pr _ (ttLift_bidegree (g:=3) le_rfl hη))

private theorem ttNativePull_lift {k : ℕ} (η : RawEndForm L₃ E₃ k) :
    ttLift hg (ttNativePull hg η)=ttPull pr (ttLift (g:=3) le_rfl η) :=
  ttLift_descend_raw hg _ (ttNativePull_deck hg η) (ttNativePull_kernel hg η) (ttNativePull_right hg η)

private def ttNativePullPure (q : ℕ) (η : BundleEndPureForm L₃ E₃ 0 q) : BundleEndPureForm L₀ E 0 q :=
  ⟨ttNativePull hg η.val,ttNativePull_smoothPure hg η.val η.property⟩

private theorem ttNativePull_D {q : ℕ} (η : BundleEndPureForm L₃ E₃ 0 q)
    (_hD : rawEndSmoothPure L₃ E₃ 0 (bundleEndDolbeaultD L₃ E₃ 0 q η)) :
    bundleEndDolbeaultD L₀ E 0 q (ttNativePullPure hg q η)=
      ttNativePull hg (bundleEndDolbeaultD L₃ E₃ 0 q η) := by
  let F := ttPull pr (ttLift (g:=3) le_rfl η.val)
  have hF := ttPull_smooth pr _ (ttLift_smooth_bidegree (g:=3) le_rfl η.property)
  have hp : ttPure F := ttPull_pure pr _ (ttLift_pure (g:=3) le_rfl η.property)
  have h0 := ttDescend_D_raw hg F (ttNativePull_deck hg η.val) (ttNativePull_kernel hg η.val) hF hp
  change bundleEndDolbeaultD L₀ E 0 q (ttNativePullPure hg q η)=ttDescend hg (ttRight (ttD F) (ttP hg)) at h0
  rw [h0]
  have he : ttD F=ttPull pr (ttD (ttLift (g:=3) le_rfl η.val)) :=
    ttPull_D pr _ (ttLift_smooth_bidegree (g:=3) le_rfl η.property)
  rw [he,show ttP hg=ttP (g:=3) le_rfl ∘ pr by funext y; simp [ttP,d5CoverProj_three],←ttPull_right]
  rw [ttLift_D_raw (g:=3) le_rfl η]
  rfl

end BidegreePullback
end
end TruthMines.Results.WeakSemiregularityObstruction
