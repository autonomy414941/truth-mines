module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeCyclePull
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCentralSigmaWitness
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
open scoped TruthMines.Core.AlgebraicGeometry.Hodge.TorusHochschildShortcuts
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false




section D4Assembly
variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "L₃" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "E" => ppavWitnessBundle g hg
local notation "E₃" => ppavWitnessBundle 3 le_rfl
local notation "pr" => ppavCoverProj g hg
local notation "d" => bundleEndDolbeaultD L₀ E
local notation "d₃" => bundleEndDolbeaultD L₃ E₃
local notation "B₀" => Pi.basisFun ℂ (Fin g)
local notation "X" => ComplexTorus L₀
local notation "X₃" => ComplexTorus L₃
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : ChartedSpace PV X := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ,PV) ∞ X := torus_isRealManifold L₀
local instance : T2Space X := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace X := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ,PV) ∞ X :=
  haveI : IsManifold 𝓘(ℂ,PV) (⊤ : ℕ∞ω) X := torus_isManifold L₀
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℂ,PV) := ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4→ℂ) E := nativeVectorBundleRealification (F:=Fin 4→ℂ) (V:=E)
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℝ,PV) :=
  nativeSmoothBundleRealification («E»:=PV) (F:=Fin 4→ℂ) (V:=E)
local instance : DiscreteTopology L₃ := (ppavPeriodData 3).fiberDiscrete 0
local instance : IsZLattice ℝ L₃ := (ppavPeriodData 3).fiberLattice 0
local instance : ChartedSpace (AbelianCover 3) X₃ := torusChartedSpace L₃
local instance : IsManifold 𝓘(ℝ,AbelianCover 3) ∞ X₃ := torus_isRealManifold L₃
local instance : T2Space X₃ := (ppavPeriodData 3).fiberT2 0
local instance : CompactSpace X₃ := (ppavPeriodData 3).fiberCompact 0
local instance : IsManifold 𝓘(ℂ,AbelianCover 3) ∞ X₃ :=
  haveI : IsManifold 𝓘(ℂ,AbelianCover 3) (⊤ : ℕ∞ω) X₃ := torus_isManifold L₃
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E₃ 𝓘(ℂ,AbelianCover 3) := ppavWitnessBundle_isHolomorphic 3 le_rfl
local instance : VectorBundle ℝ (Fin 4→ℂ) E₃ := nativeVectorBundleRealification (F:=Fin 4→ℂ) (V:=E₃)
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E₃ 𝓘(ℝ,AbelianCover 3) :=
  nativeSmoothBundleRealification («E»:=AbelianCover 3) (F:=Fin 4→ℂ) (V:=E₃)

/-- The remaining scalar trace comparison is isolated as an explicit
hypothesis in this internal assembly. No geometric comparison is assumed
by the frozen claim. -/
private abbrev ttSigmaPullTraceExact {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (c₃ : d4WitnessCharts (g:=3) le_rfl κ)
    (η : bundleEndDolbeaultClosed L₃ E₃ 0 2),
    canonicalSemiregularity L₃ E₃ c₃ ((bundleEndDolbeaultExact L₃ E₃ 0 2).mkQ η)=0 →
    ∀ q : Fin (g-1), ∃ G : torusPureForms (k := q.val+(q.val+1)) L₀ q.val,
      TorusDolbeault.dTypeMinus q.val G.val =
        (sigmaOnCycles L₀ E c q.val (ttPullNativeCycle hg η)).val

private theorem ttCanonicalSigma_noninjective_of_trace_exact {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (htrace : ttSigmaPullTraceExact hg c) :
      ¬ Function.Injective (canonicalSemiregularity L₀ E c) := by
  classical
  obtain ⟨κ,hκF,hκD,⟨c₃⟩⟩ := ppavWitnessBundle_exists_weightedCharts 3 le_rfl
  letI : Fintype κ := hκF
  letI : DecidableEq κ := hκD
  obtain ⟨η,hη,hσ⟩ := ttCentralSigma_witness c₃
  let U := ttPullNativeCycle hg η
  have hU : U∉bundleEndDolbeaultExact L₀ E 0 2 := ttNativePullCycle_nonexact hg η hη
  let u := (bundleEndDolbeaultExact L₀ E 0 2).mkQ U
  have hu : u≠0 := fun h=>hU ((Submodule.Quotient.mk_eq_zero _).mp h)
  have hσg : canonicalSemiregularity L₀ E c u=0 := by
    ext q
    rw [canonicalSemiregularity_component L₀ E c U q,DFinsupp.zero_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    obtain ⟨G,hG⟩ := htrace κ c₃ η hσ q
    exact (mem_torusDolbeaultExact_succ_iff L₀ q.val (q.val+1) _).mpr ⟨G,hG⟩
  intro h
  apply hu
  exact h (by rw [hσg,map_zero])

set_option maxHeartbeats 750000 in
/-- Assemble the genuine semiregularity conclusions from the four specified
native comparisons. This helper is conditional; the final proof must
provide each comparison for the actual witness and every chart system. -/
theorem ppavWitnessBundle_weakSemiregularity_of_comparisons {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι)
    (hb : ∀ u v : AbelianCover g,
      canonicalAtiyahHKR L₀ E c (d4BivectorGen L₀ ![u,v]) =
        canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg u) v) -
        canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg v) u) -
        canonicalAtiyahHKR L₀ E c (d4ScalarGen L₀ (d4ThetaPair hg u v)))
    (hsym : ∀ u v : AbelianCover g,
      canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg u) v) +
        canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg v) u) = 0)
    (htrans : ∀ z : AbelianCover g, ppavCoverProj g hg z = 0 →
      ∀ β : torusPureCovectors («E» := AbelianCover g) 0 1,
        canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ β z)=0)
    (htrace : ttSigmaPullTraceExact hg c) :
    (∃ (ev : TorusHT2 L₀→ₗ[ℂ]BundleDolbeaultExt L₀ E 2)
        (σ : BundleDolbeaultExt L₀ E 2→ₗ[ℂ]⨁ q : Fin (g-1),TorusDolbeaultCohomology L₀ q.val (q.val+2)),
      IsCanonicalAtiyahHKR L₀ E c ev ∧ IsCanonicalSemiregularity L₀ E c σ) ∧
    (∀ (ev : TorusHT2 L₀→ₗ[ℂ]BundleDolbeaultExt L₀ E 2)
        (σ : BundleDolbeaultExt L₀ E 2→ₗ[ℂ]⨁ q : Fin (g-1),TorusDolbeaultCohomology L₀ q.val (q.val+2)),
      IsCanonicalAtiyahHKR L₀ E c ev→IsCanonicalSemiregularity L₀ E c σ→
      ObeysBuchweitzFlenner L₀ E ev σ ∧ Function.Injective (σ.domRestrict (LinearMap.range ev)) ∧
      (g=3→Module.finrank ℂ (LinearMap.range ev)=6) ∧ ¬Function.Surjective ev ∧ ¬Function.Injective σ) := by
  classical
  have hup : Module.finrank ℂ (LinearMap.range (canonicalAtiyahHKR L₀ E c)) ≤
      6+6*(g-3)+Nat.choose (g-3) 2 :=
    d4Composite_rank_upper_of_relations hg (canonicalAtiyahHKR L₀ E c) hb hsym htrans
  have hnon := ttCanonicalSigma_noninjective_of_trace_exact hg c htrace
  have hcomplete := d4Complete_of_comparisons hg c hb hup hnon
  refine ⟨exists_canonicalAtiyahHKR_semiregularity L₀ E c,?_⟩
  intro ev' σ' hev hσ
  rw [canonicalAtiyahHKR_unique L₀ E c hev,canonicalSemiregularity_unique L₀ E c hσ]
  exact hcomplete

end D4Assembly
end
end TruthMines.Results.WeakSemiregularityObstruction
