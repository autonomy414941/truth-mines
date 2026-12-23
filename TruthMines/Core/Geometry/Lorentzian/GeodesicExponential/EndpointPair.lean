module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.Endpoint
import Mathlib.Tactic.Abel

/-! # Joint endpoint map: local two-point boundary value theorem

The differential at the zero section is the invertible map
(u,w) ↦ (u,u+w). This supplies a smooth inverse depending on both
nearby endpoints, not only an exponential at one fixed base point.
-/
@[expose] public noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.SprayFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} {x₀ : E}
variable (F : SprayFlow Γ U x₀)

/-- The base point and the unit affine-time endpoint. -/
def endpointPair (τ : ℝ) (q : E × E) : E × E :=
  (q.1,F.endpoint τ q.1 q.2)

/-- The shear which is the derivative of the joint endpoint map. -/
private def endpointLinear : (E × E) ≃L[ℝ] (E × E) where
  toLinearEquiv :=
    { toFun := fun q => (q.1,q.1+q.2)
      invFun := fun q => (q.1,q.2-q.1)
      left_inv := by intro q; ext <;> simp
      right_inv := by intro q; ext <;> simp
      map_add' := by intro q z; ext <;> simp; abel
      map_smul' := by intro a q; ext <;> simp [smul_add] }
  continuous_toFun := continuous_fst.prodMk (continuous_fst.add continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst)

/-- At any base point on the zero section, the coordinate endpoint pair
has the covariantly expected invertible differential. -/
private theorem endpointPair_hasFDerivAt_zero (hU : IsOpen U) (hSpray : ContDiffOn ℝ ∞ (spray Γ) (U ×ˢ (univ : Set E)))
    {τ : ℝ} (ht : τ ∈ Ioo (-F.δ) F.δ) (hτ : τ ≠ 0) :
    HasFDerivAt (F.endpointPair τ)
      (endpointLinear (E := E) : E × E →L[ℝ] E × E) (x₀,0) := by
  let f := fun q : E × E => F.endpoint τ q.1 q.2
  have hmem := F.endpointDomain_zero τ
  have hd := ((F.endpoint_smooth ht).contDiffAt
    ((F.endpointDomain_open τ).mem_nhds hmem)).differentiableAt (by simp)
  let L : E × E →L[ℝ] E := fderiv ℝ f (x₀,0)
  have dh : HasFDerivAt f L (x₀,0) := hd.hasFDerivAt
  have hbase : ∀ᶠ x : E in 𝓝 x₀, F.endpoint τ x 0 = x := by
    have he' : ∀ᶠ x : E in 𝓝 x₀, (x,(0:E)) ∈ ball (x₀,0) F.r :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using (ball_mem_nhds (x₀,(0:E)) F.r_pos))
    filter_upwards [he'] with x hx
    exact F.endpoint_zero hU hSpray ht hx
  have h1 : ∀ u : E, L (u,0) = u := by
    have h := dh.comp x₀ (ContinuousLinearMap.inl ℝ E E).hasFDerivAt
    have h' : HasFDerivAt (fun x => F.endpoint τ x 0)
        (L.comp (ContinuousLinearMap.inl ℝ E E)) x₀ := h
    have hi := (hasFDerivAt_id (𝕜 := ℝ) x₀).congr_of_eventuallyEq hbase
    intro u
    exact DFunLike.congr_fun (h'.unique hi) u
  have h2 : ∀ v : E, L (0,v) = v := by
    have hg : HasFDerivAt (fun v : E => (x₀,v)) (ContinuousLinearMap.inr ℝ E E) 0 := by
      have h := (hasFDerivAt_const (0:E) (c := x₀)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0:E))
      have e : (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E) =
          ContinuousLinearMap.inr ℝ E E := by
        apply ContinuousLinearMap.ext
        intro v
        ext <;> simp
      exact e ▸ h
    have h := dh.comp 0 hg
    have h' : HasFDerivAt (F.endpoint τ x₀) (L.comp (ContinuousLinearMap.inr ℝ E E)) 0 := h
    have hi := F.endpoint_hasFDerivAt_zero hU hSpray ht hτ (mem_ball_self F.r_pos)
    intro v
    exact DFunLike.congr_fun (h'.unique hi) v
  have hL : L = ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E := by
    apply ContinuousLinearMap.ext
    intro q
    have e : (q.1,(0:E)) + (0,q.2) = q := by ext <;> simp
    change L q = q.1+q.2
    rw [← e,map_add,h1,h2]
    simp
  have he := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.prodMk dh
  have hlin : (ContinuousLinearMap.fst ℝ E E).prod L =
      (endpointLinear (E := E) : E × E →L[ℝ] E × E) := by
    rw [hL]
    rfl
  exact hlin ▸ he

/-- The initial state is uniquely and smoothly determined by sufficiently
nearby pairs of endpoints. The domain and target are honest open sets;
the inverse is the local inverse of the actual normalized geodesic flow. -/
theorem endpointPair_local_diffeomorphism (hU : IsOpen U) (hSpray : ContDiffOn ℝ ∞ (spray Γ) (U ×ˢ (univ : Set E)))
    {τ : ℝ} (ht : τ ∈ Ioo (-F.δ) F.δ) (hτ : τ ≠ 0) :
    ∃ e : OpenPartialHomeomorph (E × E) (E × E),
      (e : E × E → E × E) = F.endpointPair τ ∧ (x₀,0) ∈ e.source ∧
      (x₀,x₀) ∈ e.target ∧ e.source ⊆ F.endpointDomain τ ∧
      ContDiffOn ℝ ∞ (e : E × E → E × E) e.source ∧
      ContDiffOn ℝ ∞ (e.symm : E × E → E × E) e.target := by
  have hs : ContDiffOn ℝ ∞ (F.endpointPair τ) (F.endpointDomain τ) :=
    contDiff_fst.contDiffOn.prodMk (F.endpoint_smooth ht)
  obtain ⟨e,he,h0,hsub,hreg,hinv⟩ := SpacelikeCollar.smoothInverseOn
    (F.endpointDomain_open τ) hs (F.endpointDomain_zero τ) endpointLinear
    (F.endpointPair_hasFDerivAt_zero hU hSpray ht hτ)
  have htarget := e.map_source h0
  rw [show e (x₀,0) = F.endpointPair τ (x₀,0) from congrFun he _] at htarget
  simp only [endpointPair,F.endpoint_zero hU hSpray ht (mem_ball_self F.r_pos)] at htarget
  exact ⟨e,he,h0,htarget,hsub,hreg,hinv⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.SprayFlow
