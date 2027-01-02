/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticHalfSpaceReference
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! # The genuine boundaryless interior of a smooth half-space manifold

The ordinary Euclidean charts are precisely the extended half-space
charts restricted to their open interior targets. The inclusion has
the genuine invertible manifold differential. This allows use of the
native maximal-flow theory without treating a boundary chart as open
in Euclidean space. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

def StaticInterior (N : Type*) [TopologicalSpace N] [ChartedSpace HalfSpace3 N] :=
  ↥(I3.interior N)

namespace StaticInterior
variable {N : Type*} [TopologicalSpace N] [ChartedSpace HalfSpace3 N] [IsManifold I3 ∞ N]
local notation "A" => StaticInterior N
local notation "I₀" => 𝓘(ℝ,Euc3)

instance : TopologicalSpace A := inferInstanceAs (TopologicalSpace ↥(I3.interior N))

def val (p : A) : N := p.1

omit [IsManifold I3 ∞ N] in
theorem val_mem (p : A) : val p∈I3.interior N := p.2

omit [IsManifold I3 ∞ N] in
theorem val_injective : Function.Injective (val (N:=N)) := Subtype.val_injective

omit [IsManifold I3 ∞ N] in
theorem val_continuous : Continuous (val (N:=N)) := continuous_subtype_val

instance [T2Space N] : T2Space A := inferInstanceAs (T2Space ↥(I3.interior N))

theorem interiorChart_point (p : A) :
    (chartAt HalfSpace3 (val p)).extend I3 (val p) ∈
      interior ((chartAt HalfSpace3 (val p)).extend I3).target :=
  (I3.isInteriorPoint_iff_of_mem_atlas (n:=∞) (by simp) (chart_mem_atlas _ _)
    (mem_chart_source _ _)).mp p.2

theorem inverse_mem (p : A) {y : Euc3}
    (hy : y∈interior ((chartAt HalfSpace3 (val p)).extend I3).target) :
    ((chartAt HalfSpace3 (val p)).extend I3).symm y∈I3.interior N := by
  let c := chartAt HalfSpace3 (val p)
  have hs := (c.extend I3).map_target (interior_subset hy)
  have hs' : (c.extend I3).symm y∈c.source := by rwa [c.extend_source] at hs
  apply (I3.isInteriorPoint_iff_of_mem_atlas (n:=∞) (by simp) (chart_mem_atlas _ _) hs').mpr
  rw [(c.extend I3).right_inv (interior_subset hy)]
  exact hy

def interiorInverse (p : A) (y : Euc3) : A := by
  classical
  exact if hy:y∈interior ((chartAt HalfSpace3 (val p)).extend I3).target then
    ⟨((chartAt HalfSpace3 (val p)).extend I3).symm y,inverse_mem p hy⟩ else p

theorem interiorInverse_val (p : A) {y : Euc3}
    (hy : y∈interior ((chartAt HalfSpace3 (val p)).extend I3).target) :
    val (interiorInverse p y)=((chartAt HalfSpace3 (val p)).extend I3).symm y := by
  classical
  unfold interiorInverse
  rw [dite_eq_left hy]
  rfl

def interiorChart (p : A) : OpenPartialHomeomorph A Euc3 where
  toFun q := (chartAt HalfSpace3 (val p)).extend I3 (val q)
  invFun := interiorInverse p
  source := val ⁻¹' (chartAt HalfSpace3 (val p)).source
  target := interior ((chartAt HalfSpace3 (val p)).extend I3).target
  map_source' := fun q hq=>(I3.isInteriorPoint_iff_of_mem_atlas (n:=∞) (by simp)
    (chart_mem_atlas _ _) hq).mp q.2
  map_target' := by
    intro y hy
    change val (interiorInverse p y)∈(chartAt HalfSpace3 (val p)).source
    rw [interiorInverse_val p hy]
    have h := ((chartAt HalfSpace3 (val p)).extend I3).map_target (interior_subset hy)
    rwa [OpenPartialHomeomorph.extend_source] at h
  left_inv' := by
    intro q hq
    have h := (I3.isInteriorPoint_iff_of_mem_atlas (n:=∞) (by simp) (chart_mem_atlas _ _) hq).mp q.2
    apply val_injective
    rw [interiorInverse_val p h]
    exact ((chartAt HalfSpace3 (val p)).extend I3).left_inv (by rwa [OpenPartialHomeomorph.extend_source])
  right_inv' := by
    intro y hy
    rw [interiorInverse_val p hy]
    exact ((chartAt HalfSpace3 (val p)).extend I3).right_inv (interior_subset hy)
  open_source := (chartAt HalfSpace3 (val p)).open_source.preimage val_continuous
  open_target := isOpen_interior
  continuousOn_toFun :=
    ((chartAt HalfSpace3 (val p)).continuousOn_extend (I:=I3)).comp val_continuous.continuousOn
      (fun q hq=>by rwa [OpenPartialHomeomorph.extend_source])
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_induced_rng.mpr
    have h := (((chartAt HalfSpace3 (val p)).continuousOn_extend_symm (I:=I3)).mono
      interior_subset).domRestrict
    convert h using 1
    funext y
    exact interiorInverse_val p y.2

theorem interiorChart_source (p : A) :
    (interiorChart p).source=val ⁻¹' (chartAt HalfSpace3 (val p)).source := rfl

theorem interiorChart_target (p : A) :
    (interiorChart p).target=interior ((chartAt HalfSpace3 (val p)).extend I3).target := rfl

theorem interiorChart_apply (p q : A) :
    interiorChart p q=(chartAt HalfSpace3 (val p)).extend I3 (val q) := rfl

theorem interiorChart_symm_val (p : A) {y : Euc3} (hy : y∈(interiorChart p).target) :
    val ((interiorChart p).symm y)=((chartAt HalfSpace3 (val p)).extend I3).symm y := by
  exact interiorInverse_val p hy

theorem interiorChart_mem_source (p : A) : p∈(interiorChart p).source := mem_chart_source _ _

instance chartedSpace : ChartedSpace Euc3 A where
  atlas := range (interiorChart (N:=N))
  chartAt := interiorChart
  mem_chart_source := interiorChart_mem_source
  chart_mem_atlas := fun p=>⟨p,rfl⟩

/-- The transitions of the interior atlas are the actual extended
half-space transitions evaluated on their open interior targets. -/
instance isManifold : IsManifold I₀ ∞ A := by
  apply isManifold_of_contDiffOn
  intro f g hf hg
  change f∈range (interiorChart (N:=N)) at hf
  change g∈range (interiorChart (N:=N)) at hg
  obtain ⟨p,rfl⟩ := hf
  obtain ⟨q,rfl⟩ := hg
  let a := chartAt HalfSpace3 (val p)
  let b := chartAt HalfSpace3 (val q)
  have ha : a∈IsManifold.maximalAtlas I3 ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hb : b∈IsManifold.maximalAtlas I3 ∞ N := IsManifold.chart_mem_maximalAtlas _
  let D := ((interiorChart p).symm.trans (interiorChart q)).source
  have hD₁ : D⊆(a.extend I3).target := fun y hy=>interior_subset hy.1
  have hD₂ : MapsTo (a.extend I3).symm D b.source := by
    intro y hy
    have heq := interiorChart_symm_val p (show y∈(interiorChart p).target from hy.1)
    rw [←heq]
    exact hy.2
  have h := (b.contMDiffOn_extend hb).comp ((contMDiffOn_extChartAt_symm (I:=I3) (n:=∞) (val p)).mono hD₁) hD₂
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => b.extend I3 ((a.extend I3).symm y)) D :=
    contMDiffOn_iff_contDiffOn.mp h
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun y=>interiorChart q ((interiorChart p).symm y))
    ((𝓘(ℝ,Euc3)).symm ⁻¹' D ∩ range (𝓘(ℝ,Euc3)))
  rw [ModelWithCorners.range_eq_univ,inter_univ]
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun y=>interiorChart q ((interiorChart p).symm y)) D
  apply hsm.congr
  intro y hy
  rw [interiorChart_apply,interiorChart_symm_val p (show y∈(interiorChart p).target from hy.1)]

theorem val_smooth : ContMDiff I₀ I3 ∞ (val (N:=N)) := by
  intro p
  let a := chartAt HalfSpace3 (val p)
  let c := interiorChart p
  have ha : a∈IsManifold.maximalAtlas I3 ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hc : c∈IsManifold.maximalAtlas I₀ ∞ A := IsManifold.chart_mem_maximalAtlas p
  have hm : MapsTo c c.source (a.extend I3).target :=
    fun q hq=>interior_subset (c.map_source hq)
  have h := (contMDiffOn_extChartAt_symm (I:=I3) (n:=∞) (val p)).comp (contMDiffOn_of_mem_maximalAtlas hc) hm
  refine (h.congr (fun q hq=>?_)).contMDiffAt (c.open_source.mem_nhds (interiorChart_mem_source p))
  exact ((a.extend I3).left_inv (by rwa [OpenPartialHomeomorph.extend_source])).symm

theorem val_deriv_bijective (p : A) : Function.Bijective (mfderiv I₀ I3 val p) := by
  let a := chartAt HalfSpace3 (val p)
  let c := interiorChart p
  have ha : a∈IsManifold.maximalAtlas I3 1 N := IsManifold.chart_mem_maximalAtlas _
  have hc : c∈IsManifold.maximalAtlas I₀ 1 A := IsManifold.chart_mem_maximalAtlas p
  have hp : val p∈a.source := mem_chart_source _ _
  have hcp : p∈c.source := interiorChart_mem_source p
  obtain ⟨B,hB⟩ := isInvertible_mfderiv_extend ha hp
  obtain ⟨E,hE⟩ := isInvertible_mfderiv_extend hc hcp
  have heq : c.extend I₀ =ᶠ[𝓝 p] (a.extend I3) ∘ val :=
    Filter.Eventually.of_forall (fun q=>interiorChart_apply p q)
  have hd : E.toContinuousLinearMap=B.toContinuousLinearMap ∘L mfderiv I₀ I3 val p := by
    rw [hE,hB,heq.mfderiv_eq,mfderiv_comp p (a.mdifferentiableAt_extend ha hp)
      ((val_smooth p).mdifferentiableAt (by simp))]
    rfl
  constructor
  · intro u v huv
    apply E.injective
    change E.toContinuousLinearMap u=E.toContinuousLinearMap v
    rw [hd]
    exact congrArg B.toContinuousLinearMap huv
  · intro v
    obtain ⟨u,hu⟩ := E.surjective (B v)
    refine ⟨u,B.injective ?_⟩
    change (B.toContinuousLinearMap ∘L mfderiv I₀ I3 val p) u = B.toContinuousLinearMap v
    rw [←hd]
    exact hu

theorem val_deriv_invertible (p : A) : (mfderiv I₀ I3 val p).IsInvertible :=
  ⟨(LinearEquiv.ofBijective (mfderiv I₀ I3 val p).toLinearMap
    (val_deriv_bijective p)).toContinuousLinearEquiv,rfl⟩

end StaticInterior
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
