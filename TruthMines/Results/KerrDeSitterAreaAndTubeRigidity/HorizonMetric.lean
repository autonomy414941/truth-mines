module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PhysicalHorizonRigidity
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonShift
import Mathlib.Tactic

/-! # Time and angle gauges are the only remaining coordinate freedoms

The same continuous linear isomorphism acts on points and on tangent
vectors. Its derivative is the map itself. The angle is shifted by a
multiple of time, so the time normalization does not change the period
of the axial direction. This is a coordinate-cover isometry, not a
regular extension through a bifurcate horizon or a classification
theorem for stationary spacetime charts. -/
@[expose] public noncomputable section
open Set
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

private def cyclicChange (s B : ℝ) (hs : s ≠ 0) : OrbitPlane ≃L[ℝ] OrbitPlane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p : OrbitPlane => (p.1 - B*p.2,s*p.2)
      invFun := fun q : OrbitPlane => (q.1 + B*(q.2/s),q.2/s)
      left_inv := by
        rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> field_simp [hs] <;> try ring
      right_inv := by
        rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> field_simp [hs] <;> try ring
      map_add' := by
        rintro ⟨x,y⟩ ⟨z,w⟩; apply Prod.ext <;> dsimp <;> ring
      map_smul' := by
        rintro r ⟨x,y⟩; apply Prod.ext <;> simp [smul_eq_mul] <;> ring }

theorem metric_reconstruction_of_fields {μ Λ a b c d : ℝ}
    (hm : μ ≠ 0)
    {F G : VacuumFields}
    (hF : F.Solves μ Λ (Rect a b c d)) (hG : G.Solves μ Λ (Rect a b c d))
    (rigid : ∃ s : ℝ, 0<s ∧ ∀p∈Rect a b c d, G.axial p=F.axial p ∧ G.twist p=F.twist p ∧
      G.conformal p=F.conformal p ∧ G.lapse p=s*F.lapse p) : F.MetricReconstruction G μ (Rect a b c d) := by
  refine ⟨shift_exists hm hF,shift_exists hm hG,?_⟩
  intro angle ψ w f
  obtain ⟨s,hs,eq⟩ := rigid
  obtain ⟨B,k⟩ := shifts_compare w f (s:=s) (fun p ip => ⟨(eq p ip).1,(eq p ip).2.1,(eq p ip).2.2.2⟩)
  let E := (chartProduct.trans ((ContinuousLinearEquiv.refl ℝ OrbitPlane).prodCongr
    (cyclicChange s B hs.ne'))).trans chartProduct.symm
  have e (x : SpacetimeModel) : chartProduct (E x) =
      ((chartProduct x).1, ((chartProduct x).2.1 - B*(chartProduct x).2.2, s*(chartProduct x).2.2)) := by
    change chartProduct (chartProduct.symm _) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  refine ⟨s,B,hs,k,E,e,?_⟩
  intro x ip v w'
  obtain ⟨v0,_,a0,u0⟩ := eq _ ip
  simp only [VacuumFields.metric,e,v0,a0,u0,k _ ip]
  ring

theorem metric_reconstruction {μ Λ a b c d C : ℝ}
    (hm : μ ≠ 0) (hl : 0 < Λ) (hx : a < b) (hy : c < d) (hc : 1 ≤ C)
    {F G : VacuumFields}
    (hF : F.Solves μ Λ (Rect a b c d)) (hG : G.Solves μ Λ (Rect a b c d))
    (rF : F.ErnstRegular (Rect a b c d)) (rG : G.ErnstRegular (Rect a b c d))
    (h : PhysicalRodData a b c d C F G) : F.MetricReconstruction G μ (Rect a b c d) := by
  exact metric_reconstruction_of_fields hm hF hG (physical_horizon_rigidity hm hl hx hy hc hF hG rF rG h)

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
