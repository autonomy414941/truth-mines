/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeCylinderHalfSpaceAtlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ImmersionDiff

/-!
# Actual differential in the recharted cylinder

The model change intertwines genuine derivatives at boundary as well as
interior points. Its proof uses the derivative within the actual range of
the model with corners.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

open Set Metric
open scoped Manifold ContDiff Topology

section RechartDerivative

variable {E E' H H' M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (e : H ≃ₜ H') (A : E ≃L[ℝ] E')
    (hA : ∀ x : H, J (e x) = A (I x))

include hA

/-- The derivative of an actual map in the recharted source is obtained by
precomposition with the inverse linear model change. -/
theorem hasMFDerivAt_rechartedSpace {F K N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N]
    (Kmod : ModelWithCorners ℝ F K) {f : M → N} {x : M}
    {f' : TangentSpace I x →L[ℝ] TangentSpace Kmod (f x)}
    (hf : HasMFDerivAt I Kmod f x f') :
    letI : ChartedSpace H' M := rechartedSpace e
    HasMFDerivAt J Kmod f x (f'.comp A.symm.toContinuousLinearMap) := by
  let : ChartedSpace H' M := rechartedSpace e
  refine ⟨hf.1, ?_⟩
  have hbase : A.symm (extChartAt J x x) = extChartAt I x x := by
    rw [rechart_extChartAt_apply I J e A hA, A.symm_apply_apply]
  have hmap : MapsTo A.symm (range J) (range I) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨e.symm y, ?_⟩
    have heq := congrArg A.symm (hA (e.symm y))
    simpa using heq.symm
  have hold : HasFDerivWithinAt (writtenInExtChartAt I Kmod x f) f'
      (range I) (extChartAt I x x) := hf.2
  rw [← hbase] at hold
  have hc := hold.comp (extChartAt J x x) A.symm.hasFDerivAt.hasFDerivWithinAt hmap
  change HasFDerivWithinAt (writtenInExtChartAt J Kmod x f)
    (f'.comp A.symm.toContinuousLinearMap) (range J) (extChartAt J x x)
  apply hc.congr
  · intro y hy
    change extChartAt Kmod (f x) (f ((extChartAt J x).symm y)) =
      extChartAt Kmod (f x) (f ((extChartAt I x).symm (A.symm y)))
    rw [rechart_extChartAt_symm_apply I J e A hA x hy]
  · have hy : extChartAt J x x ∈ range J := mem_range_self _
    change extChartAt Kmod (f x) (f ((extChartAt J x).symm (extChartAt J x x))) =
      extChartAt Kmod (f x) (f ((extChartAt I x).symm (A.symm (extChartAt J x x))))
    rw [rechart_extChartAt_symm_apply I J e A hA x hy]

theorem mfderiv_rechartedSpace {F K N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N]
    (Kmod : ModelWithCorners ℝ F K) {f : M → N} {x : M}
    (hf : MDifferentiableAt I Kmod f x) :
    letI : ChartedSpace H' M := rechartedSpace e
    mfderiv J Kmod f x = (mfderiv I Kmod f x).comp A.symm.toContinuousLinearMap :=
  by
    let : ChartedSpace H' M := rechartedSpace e
    exact (hasMFDerivAt_rechartedSpace I J e A hA Kmod hf.hasMFDerivAt).mfderiv

end RechartDerivative

section CylinderDifferential

variable {L : ℝ} [Fact (0 < L)]

/-- The two actual embedded cylinder coordinates. -/
def cylinderRadialCoordinate (z : ClosedCylinder3 L) : ℝ := z.1

def cylinderDirectionCoordinate (z : ClosedCylinder3 L) : Euc3 := z.2

theorem cylinderRadialCoordinate_smooth :
    ContMDiff I3 𝓘(ℝ, ℝ) ∞ (cylinderRadialCoordinate (L := L)) := by
  apply contMDiff_rechartedSpace cylinderModelWithCorners I3 cylinderModelHomeomorph
    cylinderJoin cylinderModelHomeomorph_coordinates
  exact (contMDiff_subtypeVal_Icc (x := 0) (y := L)).comp contMDiff_fst

theorem cylinderDirectionCoordinate_smooth :
    ContMDiff I3 𝓘(ℝ, Euc3) ∞ (cylinderDirectionCoordinate (L := L)) := by
  let : Fact (Module.finrank ℝ Euc3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  apply contMDiff_rechartedSpace cylinderModelWithCorners I3 cylinderModelHomeomorph
    cylinderJoin cylinderModelHomeomorph_coordinates
  exact (contMDiff_coe_sphere (E := Euc3) (n := 2)).comp contMDiff_snd

/-- Exact radial differential under the native product and rechart. -/
theorem cylinderRadialCoordinate_mfderiv (z : ClosedCylinder3 L) (w : Euc3) :
    mfderiv I3 𝓘(ℝ, ℝ) cylinderRadialCoordinate z w =
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun v : Icc (0 : ℝ) L => (v : ℝ))
        z.1 (cylinderJoin.symm w).1 := by
  have hi := (contMDiff_subtypeVal_Icc (x := 0) (y := L) (n := ∞)).mdifferentiable
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hf : ContMDiff cylinderModelWithCorners 𝓘(ℝ, ℝ) ∞
      (cylinderRadialCoordinate (L := L)) :=
    (contMDiff_subtypeVal_Icc (x := 0) (y := L)).comp contMDiff_fst
  rw [mfderiv_rechartedSpace cylinderModelWithCorners I3 cylinderModelHomeomorph
    cylinderJoin cylinderModelHomeomorph_coordinates 𝓘(ℝ, ℝ)
    ((hf z).mdifferentiableAt (by simp))]
  change mfderiv cylinderModelWithCorners 𝓘(ℝ, ℝ)
    ((fun v : Icc (0 : ℝ) L => (v : ℝ)) ∘ Prod.fst) z (cylinderJoin.symm w) = _
  rw [mfderiv_comp z (hi z.1) mdifferentiableAt_fst, mfderiv_fst]
  rfl

/-- Exact sphere inclusion differential under the native product and rechart. -/
theorem cylinderDirectionCoordinate_mfderiv (z : ClosedCylinder3 L) (w : Euc3) :
    mfderiv I3 𝓘(ℝ, Euc3) cylinderDirectionCoordinate z w =
      mfderiv (𝓡 2) 𝓘(ℝ, Euc3) (fun v : sphere (0 : Euc3) 1 => (v : Euc3))
        z.2 (cylinderJoin.symm w).2 := by
  let : Fact (Module.finrank ℝ Euc3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hi := (contMDiff_coe_sphere (E := Euc3) (n := 2) (m := ∞)).mdifferentiable
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hf : ContMDiff cylinderModelWithCorners 𝓘(ℝ, Euc3) ∞
      (cylinderDirectionCoordinate (L := L)) :=
    (contMDiff_coe_sphere (E := Euc3) (n := 2)).comp contMDiff_snd
  rw [mfderiv_rechartedSpace cylinderModelWithCorners I3 cylinderModelHomeomorph
    cylinderJoin cylinderModelHomeomorph_coordinates 𝓘(ℝ, Euc3)
    ((hf z).mdifferentiableAt (by simp))]
  change mfderiv cylinderModelWithCorners 𝓘(ℝ, Euc3)
    ((fun v : sphere (0 : Euc3) 1 => (v : Euc3)) ∘ Prod.snd) z
      (cylinderJoin.symm w) = _
  rw [mfderiv_comp z (hi z.2) mdifferentiableAt_snd, mfderiv_snd]
  rfl

/-- Every direction differential is truly tangent to the sphere. -/
theorem cylinderDirectionCoordinate_orthogonal (z : ClosedCylinder3 L) (w : Euc3) :
    inner ℝ (cylinderDirectionCoordinate z)
      (mfderiv I3 𝓘(ℝ, Euc3) cylinderDirectionCoordinate z w) = 0 := by
  let : Fact (Module.finrank ℝ Euc3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [cylinderDirectionCoordinate_mfderiv]
  have hrange : (mfderiv (𝓡 2) 𝓘(ℝ, Euc3)
      (fun v : sphere (0 : Euc3) 1 => (v : Euc3)) z.2).range =
        (ℝ ∙ (z.2 : Euc3))ᗮ := by
    convert! range_mvfderiv_subtypeVal (n := 2) z.2
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  change _ ∈ (ℝ ∙ (z.2 : Euc3))ᗮ
  rw [← hrange]
  exact ⟨(cylinderJoin.symm w).2, rfl⟩

/-- Vanishing of both components of the differential forces the actual
tangent vector to vanish. -/
theorem cylinderCoordinates_mfderiv_eq_zero (z : ClosedCylinder3 L) (w : Euc3)
    (hR : mfderiv I3 𝓘(ℝ, ℝ) cylinderRadialCoordinate z w = 0)
    (hS : mfderiv I3 𝓘(ℝ, Euc3) cylinderDirectionCoordinate z w = 0) :
    w = 0 := by
  let : Fact (Module.finrank ℝ Euc3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [cylinderRadialCoordinate_mfderiv] at hR
  rw [cylinderDirectionCoordinate_mfderiv] at hS
  have hri := ((isImmersionOfComplement_subtypeVal_Icc (x := 0) (y := L) (n := ∞))
    z.1).mfderiv_injective (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hsi : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, Euc3)
      (fun v : sphere (0 : Euc3) 1 => (v : Euc3)) z.2) := by
    convert! injective_mvfderiv_subtypeVal_sphere (n := 2) z.2
  have hr : (cylinderJoin.symm w).1 = 0 := hri (hR.trans (map_zero _).symm)
  have hs : (cylinderJoin.symm w).2 = 0 := hsi (hS.trans (map_zero _).symm)
  apply cylinderJoin.symm.injective
  rw [map_zero]
  exact Prod.ext hr hs

/-- The actual manifold derivative of the shell embedding, including on
the boundary, has the stated radial/angular formula. -/
theorem closedCylinder_param_mfderiv (z : ClosedCylinder3 L) (w : Euc3) :
    mfderiv I3 𝓘(ℝ, Euc3) (fun p : ClosedCylinder3 L =>
      (cylinderToShell p : Euc3)) z w =
      shellTangent (z.1 : ℝ) (mfderiv I3 𝓘(ℝ, ℝ) cylinderRadialCoordinate z w)
        (z.2 : Euc3) (mfderiv I3 𝓘(ℝ, Euc3) cylinderDirectionCoordinate z w) := by
  have hR := ((cylinderRadialCoordinate_smooth (L := L)) z).mdifferentiableAt (by simp)
  have hS := ((cylinderDirectionCoordinate_smooth (L := L)) z).mdifferentiableAt (by simp)
  let f := fun p : ClosedCylinder3 L => (cylinderRadialCoordinate p,
    cylinderDirectionCoordinate p)
  let Dr : Euc3 →L[ℝ] ℝ := mfderiv I3 𝓘(ℝ, ℝ) cylinderRadialCoordinate z
  let Ds : Euc3 →L[ℝ] Euc3 := mfderiv I3 𝓘(ℝ, Euc3) cylinderDirectionCoordinate z
  have hf : HasMFDerivAt I3 𝓘(ℝ, ℝ × Euc3) f z (Dr.prod Ds) := by
    refine ⟨hR.continuousAt.prodMk hS.continuousAt, ?_⟩
    exact hR.hasMFDerivAt.2.prodMk hS.hasMFDerivAt.2
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × Euc3) 𝓘(ℝ, Euc3)
      (fun p : ℝ × Euc3 => (1 + p.1) • p.2) (f z) :=
    (contDiff_shellParam.contMDiff _).mdifferentiableAt (by simp)
  change mfderiv I3 𝓘(ℝ, Euc3)
    ((fun p : ℝ × Euc3 => (1 + p.1) • p.2) ∘ f) z w = _
  rw [mfderiv_comp z hg hf.mdifferentiableAt, hf.mfderiv]
  change mfderiv 𝓘(ℝ, ℝ × Euc3) 𝓘(ℝ, Euc3) (fun p : ℝ × Euc3 =>
    (1 + p.1) • p.2) (f z) (Dr w, Ds w) = _
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun p : ℝ × Euc3 => (1 + p.1) • p.2) (f z) (Dr w, Ds w) = _
  rw [fderiv_shellParam]
  rfl

/-- The derivative of the genuine global shell parametrization is bijective
at each point, not just away from the horizons. -/
theorem closedCylinder_param_mfderiv_bijective (z : ClosedCylinder3 L) :
    Function.Bijective (mfderiv I3 𝓘(ℝ, Euc3) (fun p : ClosedCylinder3 L =>
      (cylinderToShell p : Euc3)) z) := by
  let D := mfderiv I3 𝓘(ℝ, Euc3) (fun p : ClosedCylinder3 L =>
    (cylinderToShell p : Euc3)) z
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro w hw
    change mfderiv I3 𝓘(ℝ, Euc3) (fun p : ClosedCylinder3 L =>
      (cylinderToShell p : Euc3)) z w = 0 at hw
    let a : ℝ := (mfderiv I3 𝓘(ℝ, ℝ) cylinderRadialCoordinate z w)
    let u : Euc3 := (mfderiv I3 𝓘(ℝ, Euc3) cylinderDirectionCoordinate z w)
    have hw' : shellTangent (z.1 : ℝ) a (z.2 : Euc3) u = 0 :=
      (closedCylinder_param_mfderiv z (show Euc3 from w)).symm.trans hw
    have hself : inner ℝ (z.2 : Euc3) (z.2 : Euc3) = 1 := by
      rw [real_inner_self_eq_norm_sq, sphere_norm_one]
      norm_num
    have horth : inner ℝ (z.2 : Euc3) u = 0 :=
      cylinderDirectionCoordinate_orthogonal z w
    have hR : a = 0 := by
      have h := congrArg (fun v : Euc3 => inner ℝ (z.2 : Euc3) v) hw'
      change inner ℝ (z.2 : Euc3) (a • (z.2 : Euc3) + (1 + (z.1 : ℝ)) • u) =
        inner ℝ (z.2 : Euc3) (0 : Euc3) at h
      simpa only [inner_add_right, real_inner_smul_right, hself, horth, mul_one,
        mul_zero, add_zero, inner_zero_right] using h
    have hS : u = 0 := by
      change a • (z.2 : Euc3) + (1 + (z.1 : ℝ)) • u = 0 at hw'
      rw [hR, zero_smul, zero_add] at hw'
      have hpos : 1 + (z.1 : ℝ) ≠ 0 := by linarith [z.1.property.1]
      exact (smul_eq_zero.mp hw').resolve_left hpos
    exact cylinderCoordinates_mfderiv_eq_zero z w hR hS
  exact ⟨hi, D.toLinearMap.injective_iff_surjective.mp hi⟩

end CylinderDifferential

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
