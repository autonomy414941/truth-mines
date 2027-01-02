/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeNariaiStaticEquations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Actual non-vacuity witness for the reviewed intrinsic static hypotheses -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Metric
open scoped ContDiff Manifold RealInnerProductSpace Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

/-- The genuine closed Nariai cylinder at unit cosmological constant. -/
def nariaiStaticTriple : CompactOrientedStaticDeSitterTriple (ClosedCylinder3 Real.pi) where
  Λ := 1
  hΛ := one_pos
  g := nariaiCylinderMetric
  riemannian := nariaiCylinderMetric_riemannian
  cov := nariaiConnection
  cov_smooth := nariaiConnection_smooth
  cov_compatible := nariaiConnection_compatible
  cov_torsionFree := nariaiConnection_torsionFree
  volForm := nariaiVolumeForm
  volForm_smooth := fun U _ => nariaiVolumeForm_smooth U
  volForm_alt₁₂ := nariaiVolumeForm_alt₁₂
  volForm_alt₂₃ := nariaiVolumeForm_alt₂₃
  volForm_nonvanishing := nariaiVolumeForm_nonvanishing
  V := nariaiLapse
  V_smooth := nariaiLapse_smooth
  gradV_smooth := nariaiLapse_gradient_smooth
  V_pos_interior := nariaiLapse_pos_interior
  V_zero_boundary := nariaiLapse_zero_boundary
  boundary_nonempty := by
    rw [← (closedCylinderHorizonData Real.pi).union_eq_boundary]
    exact (closedCylinderHorizonData Real.pi).nonempty_Hb.mono subset_union_left
  gradV_nonvanishing_boundary := nariaiLapse_gradient_nonvanishing_boundary
  static_ricci := nariaiLapse_staticRicci
  static_laplacian := nariaiLapse_staticLaplacian

/-- An actual tangent orthonormal frame with the native radial unit as its
first vector, obtained by the finite-dimensional orthonormal extension theorem. -/
theorem nariai_orthonormal_radial_basis (p : ClosedCylinder3 Real.pi) :
    ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace I3 p),
      b 0=nariaiRadialUnit p ∧
      ∀ i j, nariaiCylinderMetric.form p (b i) (b j)=if i=j then 1 else 0 := by
  classical
  let T := TangentSpace I3 p
  let g := nariaiCylinderMetric (L:=Real.pi)
  let C : InnerProductSpace.Core ℝ T :=
    { inner := fun u v => g.form p u v
      conj_inner_symm := fun u v => by simp [g.symmetric p u v]
      re_inner_nonneg := fun v => by
        change 0≤g.form p v v
        by_cases h : v=0
        · simp [h]
        · exact (nariaiCylinderMetric_riemannian p v h).le
      add_left := fun u v w => by simp
      smul_left := fun r u v => by simp
      definite := fun v h => by
        by_contra hv
        exact (nariaiCylinderMetric_riemannian p v hv).ne' h }
  let _ : InnerProductSpace.Core ℝ T := C
  let _ : NormedAddCommGroup T := C.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ T := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ T)
  let e : Fin 3 → T := fun _ => nariaiRadialUnit p
  let A : Set (Fin 3) := {0}
  have he : Orthonormal ℝ (A.domRestrict e) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val=0 := i.property
    have hj : j.val=0 := j.property
    have hij : i=j := Subtype.ext (hi.trans hj.symm)
    change g.form p (nariaiRadialUnit p) (nariaiRadialUnit p)=if i=j then 1 else 0
    rw [nariaiRadialUnit_norm]
    simp [hij]
  have hd : Module.finrank ℝ T = Fintype.card (Fin 3) := by
    change Module.finrank ℝ Euc3 = _
    simp [Euc3]
  obtain ⟨B,hB⟩ := he.exists_orthonormalBasis_extension_of_card_eq hd
  refine ⟨B.toBasis,hB 0 (by simp [A]),?_⟩
  intro i j
  exact (orthonormal_iff_ite.mp B.orthonormal) i j

theorem nariaiStatic_simpleSpectrum : HasSimpleLeastRicciSpectrum nariaiStaticTriple := by
  intro p
  obtain ⟨b,hb,hg⟩ := nariai_orthonormal_radial_basis p
  have hr (i : Fin 3) : cylinderRadialDifferential p (b i)=if i=0 then 1 else 0 := by
    rw [← nariaiRadialUnit_pair,← hb,hg]
    by_cases h : i=0
    · subst i; simp
    · simp [h,Ne.symm h]
  refine ⟨0,1,1,zero_lt_one,zero_le_one,le_rfl,fun i => b i,hg,?_⟩
  intro i j
  change ricciTensor nariaiConnection nariaiConnection_smooth nariaiConnection_torsionFree p
    (b i) (b j) = _
  rw [nariaiRicci_actual_eq]
  have h := nariaiAngularPair_metric p (b i) (b j)
  rw [hg,hr,hr] at h
  fin_cases i <;> fin_cases j <;> norm_num at h ⊢ <;> linarith

theorem nariaiStatic_isometric : IsIsometricUpToLapseScaleToStaticNariai nariaiStaticTriple := by
  have hL : Real.pi/Real.sqrt nariaiStaticTriple.Λ=Real.pi := by
    change Real.pi/Real.sqrt 1=Real.pi
    rw [Real.sqrt_one,div_one]
  unfold IsIsometricUpToLapseScaleToStaticNariai
  generalize h : Real.pi/Real.sqrt nariaiStaticTriple.Λ = l
  have hl : l=Real.pi := h.symm.trans hL
  clear h
  subst l
  refine ⟨1,closedCylinderShellHomeomorph Real.pi,one_pos,?_⟩
  refine ⟨closedCylinder_param_smooth Real.pi,closedCylinder_param_mfderiv_bijective,?_,?_⟩
  · intro p u v
    change nariaiCylinderForm p u v =
      warpedShellAmbientForm (fun _=> (1:ℝ)⁻¹) (nariaiParam p) (nariaiDerivative p u) (nariaiDerivative p v)
    rw [inv_one,← nariaiAmbientBilin_apply]
    rfl
  · intro p
    change Real.sin (cylinderRadialCoordinate p)=1*Real.sin (Real.sqrt 1*(‖nariaiParam p‖-1))
    rw [Real.sqrt_one,one_mul,one_mul,show ‖nariaiParam p‖=1+(p.1:ℝ) from cylinderToShell_norm p]
    change Real.sin (p.1:ℝ)=Real.sin (1+(p.1:ℝ)-1)
    ring_nf

/-- This is exactly the reviewed non-vacuity conjunct, not a new assertion
about arbitrary shells. -/
theorem nariaiStatic_realizes_hypotheses :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace HalfSpace3 M)
      (_ : IsManifold I3 ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (_ : ConnectedSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M)
      (S : CompactOrientedStaticDeSitterTriple M) (_H : TwoConnectedHorizonData (M := M)),
    S.Λ=1 ∧ HasSimpleLeastRicciSpectrum S ∧ IsIsometricUpToLapseScaleToStaticNariai S := by
  let M := ClosedCylinder3 Real.pi
  let : ConnectedSpace M := closedCylinder_connectedSpace Real.pi
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  exact ⟨M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,nariaiStaticTriple,closedCylinderHorizonData Real.pi,rfl,
    nariaiStatic_simpleSpectrum,nariaiStatic_isometric⟩

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
