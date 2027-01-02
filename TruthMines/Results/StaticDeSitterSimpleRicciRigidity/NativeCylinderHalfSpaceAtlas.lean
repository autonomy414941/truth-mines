/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeSphericalShellCoordinates
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Tactic.FinCases

/-!
# The closed cylinder with its actual three-dimensional half-space atlas

A genuine change of model is made from the product of a one-dimensional
half-space and a Euclidean two-space. The transition domains are transported
by a continuous linear equivalence, not replaced by the whole ambient space.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

open Set Metric
open scoped Manifold ContDiff Topology

section Rechart

variable {E E' H H' M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M]

/-- Transport the *targets* of the actual atlas charts along a global
homeomorphism of model spaces. -/
@[instance_reducible]
def rechartedSpace (e : H ≃ₜ H') : ChartedSpace H' M where
  atlas := (fun f : OpenPartialHomeomorph M H =>
    f.trans e.toOpenPartialHomeomorph) '' atlas H M
  chartAt x := (chartAt H x).trans e.toOpenPartialHomeomorph
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨chartAt H x, chart_mem_atlas _ x, rfl⟩

variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (e : H ≃ₜ H') (A : E ≃L[ℝ] E')
    (hA : ∀ x : H, J (e x) = A (I x))

include hA

private theorem rechart_range : range J = A '' range I := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨I (e.symm x), ⟨e.symm x, rfl⟩, by rw [← hA, e.apply_symm_apply]⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, hA x⟩

private theorem rechart_inverse_on_range {y : E'} (hy : y ∈ range J) :
    I.symm (A.symm y) = e.symm (J.symm y) := by
  obtain ⟨x, rfl⟩ := hy
  rw [J.left_inv x, ← e.apply_symm_apply x, hA, A.symm_apply_apply]
  rw [I.left_inv, e.symm_apply_apply]

/-- Smooth chart transitions are transported by the actual linear coordinate
change. Only the literal range of the model with corners is used. -/
theorem isManifold_rechartedSpace [IsManifold I ∞ M] :
    letI : ChartedSpace H' M := rechartedSpace e
    IsManifold J ∞ M := by
  let : ChartedSpace H' M := rechartedSpace e
  apply isManifold_of_contDiffOn
  intro f g hf hg
  change f ∈ (fun c : OpenPartialHomeomorph M H =>
    c.trans e.toOpenPartialHomeomorph) '' atlas H M at hf
  change g ∈ (fun c : OpenPartialHomeomorph M H =>
    c.trans e.toOpenPartialHomeomorph) '' atlas H M at hg
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have h₀ := ((contDiffGroupoid ∞ I).compatible hf₀ hg₀).1
  let D := J.symm ⁻¹' (((f₀.trans e.toOpenPartialHomeomorph).symm).trans
    (g₀.trans e.toOpenPartialHomeomorph)).source ∩ range J
  have hD : MapsTo A.symm D (I.symm ⁻¹' (f₀.symm.trans g₀).source ∩ range I) := by
    intro y hy
    have hinv := rechart_inverse_on_range I J e A hA hy.2
    refine ⟨?_, ?_⟩
    · change I.symm (A.symm y) ∈ (f₀.symm.trans g₀).source
      rw [hinv]
      have hmem := hy.1
      change J.symm y ∈ (((f₀.trans e.toOpenPartialHomeomorph).symm).trans
        (g₀.trans e.toOpenPartialHomeomorph)).source at hmem
      simpa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.coe_trans_symm,
        Function.comp_apply] using hmem
    · have hyR : y ∈ range J := hy.2
      rw [rechart_range I J e A hA] at hyR
      obtain ⟨z, hz, heq⟩ := hyR
      rw [← heq, A.symm_apply_apply]
      exact hz
  have hcd := A.contDiff.comp_contDiffOn (h₀.comp A.symm.contDiff.contDiffOn hD)
  apply hcd.congr
  intro y hy
  change J ((g₀.trans e.toOpenPartialHomeomorph)
    ((f₀.trans e.toOpenPartialHomeomorph).symm (J.symm y))) =
    A (I (g₀ (f₀.symm (I.symm (A.symm y)))))
  rw [rechart_inverse_on_range I J e A hA hy.2]
  simp [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, hA]

/-- The extended chart in the new model is literally the linear
transformation of the extended chart in the old model. -/
theorem rechart_extChartAt_apply (x y : M) :
    letI : ChartedSpace H' M := rechartedSpace e
    extChartAt J x y = A (extChartAt I x y) := by
  change J (e (chartAt H x y)) = A (I (chartAt H x y))
  exact hA _

/-- The inverse chart identity holds on the entire range of the new corner model. -/
theorem rechart_extChartAt_symm_apply (x : M) {y : E'} (hy : y ∈ range J) :
    letI : ChartedSpace H' M := rechartedSpace e
    (extChartAt J x).symm y = (extChartAt I x).symm (A.symm y) := by
  change (chartAt H x).symm (e.symm (J.symm y)) =
    (chartAt H x).symm (I.symm (A.symm y))
  rw [rechart_inverse_on_range I J e A hA hy]

/-- A smooth map out of the product model is smooth out of the recharted
model, with the same actual function. -/
theorem contMDiff_rechartedSpace {F K N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N]
    (Kmod : ModelWithCorners ℝ F K) {n : ℕ∞ω} {f : M → N}
    (hf : ContMDiff I Kmod n f) :
    letI : ChartedSpace H' M := rechartedSpace e
    ContMDiff J Kmod n f := by
  let : ChartedSpace H' M := rechartedSpace e
  intro x
  rw [contMDiffAt_iff]
  have hx := contMDiffAt_iff.mp (hf x)
  refine ⟨hx.1, ?_⟩
  have hbase : A.symm (extChartAt J x x) = extChartAt I x x := by
    rw [rechart_extChartAt_apply I J e A hA, A.symm_apply_apply]
  have hmap : MapsTo A.symm (range J) (range I) := by
    intro y hy
    rw [rechart_range I J e A hA] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simpa using hz
  have hcd := hx.2
  rw [← hbase] at hcd
  have hh := hcd.comp (extChartAt J x x) A.symm.contDiff.contDiffWithinAt hmap
  apply hh.congr
  · intro y hy
    change extChartAt Kmod (f x) (f ((extChartAt J x).symm y)) =
      extChartAt Kmod (f x) (f ((extChartAt I x).symm (A.symm y)))
    rw [rechart_extChartAt_symm_apply I J e A hA x hy]
  · have hy : extChartAt J x x ∈ range J := mem_range_self _
    change extChartAt Kmod (f x) (f ((extChartAt J x).symm (extChartAt J x x))) =
      extChartAt Kmod (f x) (f ((extChartAt I x).symm (A.symm (extChartAt J x x))))
    rw [rechart_extChartAt_symm_apply I J e A hA x hy]

/-- Recharting does not change the actual interior or boundary. -/
theorem rechart_interior_eq :
    letI : ChartedSpace H' M := rechartedSpace e
    J.interior M = I.interior M := by
  let : ChartedSpace H' M := rechartedSpace e
  ext x
  change extChartAt J x x ∈ interior (range J) ↔
    extChartAt I x x ∈ interior (range I)
  rw [rechart_extChartAt_apply I J e A hA]
  change extChartAt I x x ∈ A ⁻¹' interior (range J) ↔ _
  rw [A.isOpenMap.preimage_interior_eq_interior_preimage A.continuous]
  rw [rechart_range I J e A hA, A.injective.preimage_image]

theorem rechart_boundary_eq :
    letI : ChartedSpace H' M := rechartedSpace e
    J.boundary M = I.boundary M := by
  let : ChartedSpace H' M := rechartedSpace e
  rw [← J.compl_interior, ← I.compl_interior, rechart_interior_eq I J e A hA]


end Rechart

abbrev Euc1 := EuclideanSpace ℝ (Fin 1)
abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
abbrev CylinderModel := ModelProd (EuclideanHalfSpace 1) Euc2
abbrev cylinderModelWithCorners :=
  (modelWithCornersEuclideanHalfSpace 1).prod (𝓘(ℝ, Euc2))

/-- Canonical finite Euclidean splitting: one normal coordinate followed by
two tangential coordinates. -/
def cylinderJoin : (Euc1 × Euc2) ≃L[ℝ] Euc3 :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 2)).symm

@[simp] lemma cylinderJoin_zero (v : Euc1 × Euc2) :
    cylinderJoin v 0 = v.1 0 := rfl

@[simp] lemma cylinderJoin_symm_zero (v : Euc3) :
    (cylinderJoin.symm v).1 0 = v 0 := rfl

/-- Literal homeomorphism from the product boundary model to the standard
three-dimensional half-space. -/
def cylinderModelHomeomorph : CylinderModel ≃ₜ HalfSpace3 where
  toFun v := ⟨cylinderJoin (v.1.val, v.2), by
    rw [cylinderJoin_zero]
    exact v.1.property⟩
  invFun v := (⟨(cylinderJoin.symm v.val).1, by
    rw [cylinderJoin_symm_zero]
    exact v.property⟩, (cylinderJoin.symm v.val).2)
  left_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (cylinderJoin.symm_apply_apply (v.1.val, v.2))
    · change (cylinderJoin.symm (cylinderJoin (v.1.val, v.2))).2 = v.2
      exact congrArg Prod.snd (cylinderJoin.symm_apply_apply (v.1.val, v.2))
  right_inv v := by
    apply Subtype.ext
    exact cylinderJoin.apply_symm_apply v.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact cylinderJoin.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (cylinderJoin.symm.continuous.comp continuous_subtype_val).fst
    · exact (cylinderJoin.symm.continuous.comp continuous_subtype_val).snd

theorem cylinderModelHomeomorph_coordinates (v : CylinderModel) :
    I3 (cylinderModelHomeomorph v) = cylinderJoin (cylinderModelWithCorners v) := rfl

/-- The standard product cylinder carries the exact prescribed half-space
chart structure. -/
instance closedCylinderChartedSpace (L : ℝ) [Fact (0 < L)] :
    ChartedSpace HalfSpace3 (ClosedCylinder3 L) :=
  rechartedSpace cylinderModelHomeomorph

instance closedCylinderIsManifold (L : ℝ) [Fact (0 < L)] :
    IsManifold I3 ∞ (ClosedCylinder3 L) :=
  isManifold_rechartedSpace cylinderModelWithCorners I3 cylinderModelHomeomorph
    cylinderJoin cylinderModelHomeomorph_coordinates

/-- The actual boundary components of the standard closed cylinder. -/
theorem closedCylinder_boundary (L : ℝ) [Fact (0 < L)] :
    I3.boundary (ClosedCylinder3 L) =
      {z : ClosedCylinder3 L | (z.1 : ℝ) = 0 ∨ (z.1 : ℝ) = L} := by
  rw [rechart_boundary_eq cylinderModelWithCorners I3 cylinderModelHomeomorph
    cylinderJoin cylinderModelHomeomorph_coordinates]
  rw [ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  ext z
  let : Fact ((0 : ℝ) ≤ L) := ⟨le_of_lt Fact.out⟩
  change (z.1 ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) L)) ∧ z.2 ∈ univ) ↔ _
  simp [Subtype.ext_iff]

/-- Ambient inclusion of the shell parametrization, smooth up to both
boundary components in the specified half-space chart structure. -/
theorem closedCylinder_param_smooth (L : ℝ) [Fact (0 < L)] :
    ContMDiff I3 𝓘(ℝ, Euc3) ∞ (fun z : ClosedCylinder3 L =>
      (cylinderToShell z : Euc3)) := by
  apply contMDiff_rechartedSpace cylinderModelWithCorners I3 cylinderModelHomeomorph
    cylinderJoin cylinderModelHomeomorph_coordinates
  change ContMDiff cylinderModelWithCorners 𝓘(ℝ, Euc3) ∞
    (fun z : ClosedCylinder3 L => (1 + (z.1 : ℝ)) • (z.2 : Euc3))
  have h1 : ContMDiff cylinderModelWithCorners 𝓘(ℝ, ℝ) ∞
      (fun z : ClosedCylinder3 L => (z.1 : ℝ)) :=
    (contMDiff_subtypeVal_Icc (x := 0) (y := L)).comp contMDiff_fst
  let : Fact (Module.finrank ℝ Euc3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h2 : ContMDiff cylinderModelWithCorners 𝓘(ℝ, Euc3) ∞
      (fun z : ClosedCylinder3 L => (z.2 : Euc3)) :=
    (contMDiff_coe_sphere (E := Euc3) (n := 2)).comp contMDiff_snd
  exact (contMDiff_const.add h1).smul h2


end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
