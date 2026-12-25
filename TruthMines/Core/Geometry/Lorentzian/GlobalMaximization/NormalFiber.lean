module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.Whitehead
public import TruthMines.Core.Geometry.Lorentzian.NormalLength.Maximization

/-! # Genuine normal charts in the joint Whitehead family

The first coordinate of the existing joint endpoint equivalence is
preserved. Restrict its fibers, transport initial velocities by the actual
chart derivative, and compose with the inverse chart. The normalized
spray identities give genuine normal charts over the whole convex region.
-/

@[expose] public noncomputable section
open Set
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.ConvexNormalFamily
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)} {c : OpenPartialHomeomorph M E} {B : Set E}
variable (F : ConvexNormalFamily D c B)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Inverting the joint endpoint map preserves its base coordinate. -/
theorem inverse_base {x y : E} (hx : x ∈ B) (hy : y ∈ B) :
    (F.endpoints.symm (x,y)).1 = x := by
  have h : (x,y) ∈ F.endpoints.target := F.target_eq ▸ ⟨hx,hy⟩
  have b := F.base _ (F.endpoints.map_target h)
  exact b.symm.trans (congrArg Prod.fst (F.endpoints.right_inv h))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A fixed-base fiber of the actual joint endpoint local equivalence. -/
def fiber (oB : IsOpen B) (x : E) (hx : x ∈ B) : OpenPartialHomeomorph E E where
  toFun := fun v => (F.endpoints (x,v)).2
  invFun := fun y => (F.endpoints.symm (x,y)).2
  source := (fun v : E => (x,v)) ⁻¹' F.endpoints.source
  target := B
  map_source' := by
    intro v hv
    have h : F.endpoints (x,v) ∈ B ×ˢ B := F.target_eq ▸ F.endpoints.map_source hv
    exact h.2
  map_target' := by
    intro y hy
    change (x,(F.endpoints.symm (x,y)).2) ∈ F.endpoints.source
    have h : (x,y) ∈ F.endpoints.target := F.target_eq ▸ ⟨hx,hy⟩
    have e : (x,(F.endpoints.symm (x,y)).2) = F.endpoints.symm (x,y) :=
      Prod.ext (F.inverse_base hx hy).symm rfl
    rw [e]
    exact F.endpoints.map_target h
  left_inv' := by
    intro v hv
    have e : (x,(F.endpoints (x,v)).2) = F.endpoints (x,v) :=
      Prod.ext (F.base (x,v) hv).symm rfl
    change (F.endpoints.symm (x,(F.endpoints (x,v)).2)).2 = v
    rw [e]
    exact congrArg Prod.snd (F.endpoints.left_inv hv)
  right_inv' := by
    intro y hy
    have h : (x,y) ∈ F.endpoints.target := F.target_eq ▸ ⟨hx,hy⟩
    change (F.endpoints (x,(F.endpoints.symm (x,y)).2)).2 = y
    have e : (x,(F.endpoints.symm (x,y)).2) = F.endpoints.symm (x,y) :=
      Prod.ext (F.inverse_base hx hy).symm rfl
    rw [e]
    exact congrArg Prod.snd (F.endpoints.right_inv h)
  continuousOn_toFun := continuous_snd.comp_continuousOn
    (F.endpoints.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => h))
  continuousOn_invFun := continuous_snd.comp_continuousOn
    (F.endpoints.symm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => (show (x,y) ∈ F.endpoints.target from F.target_eq ▸ ⟨hx,hy⟩)))
  open_source := F.endpoints.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := oB

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem fiber_smooth (oB : IsOpen B) {x : E} (hx : x ∈ B) :
    ContDiffOn ℝ ∞ (F.fiber oB x hx : E → E) (F.fiber oB x hx).source :=
by
  change ContDiffOn ℝ ∞ (fun v : E => (F.endpoints (x,v)).2)
    ((fun v : E => (x,v)) ⁻¹' F.endpoints.source)
  exact contDiff_snd.comp_contDiffOn (F.smooth_endpoints.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem fiber_inverse_smooth (oB : IsOpen B) {x : E} (hx : x ∈ B) :
    ContDiffOn ℝ ∞ ((F.fiber oB x hx).symm : E → E) B :=
by
  change ContDiffOn ℝ ∞ (fun y : E => (F.endpoints.symm (x,y)).2) B
  exact contDiff_snd.comp_contDiffOn (F.smooth_inverse.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => (show (x,y) ∈ F.endpoints.target from F.target_eq ▸ ⟨hx,hy⟩)))

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.ConvexNormalFamily
