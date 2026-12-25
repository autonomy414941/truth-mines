module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.CurveConnection
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.Endpoint
import Mathlib.Tactic.Linarith

/-! # Actual affine geodesics constructed from the coordinate spray -/
@[expose] public noncomputable section
open Filter Set Metric Bundle
open scoped ContDiff Topology Manifold
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- The genuine curve obtained from the smooth flow of the connection
symbol in any chosen atlas chart. Its affine initial velocity projects
to the prescribed vector v. -/
theorem realize_geodesic_explicit (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (D : Conn)
    {x₀ : E} (F : SprayFlow (fun y => AtlasChart.connectionSymbol b c D (c.symm y)) c.target x₀)
    {τ : ℝ} (hτ : 0 < τ) (htime : 2*τ < F.δ)
    {x v : E} (hinit : (x,v) ∈ F.endpointDomain τ) :
    let γ : ℝ → M := fun t => c.symm (F.flow (τ*t) (x,τ⁻¹ • v)).1
    IsGeodesicOn D γ (Ioo (-2 : ℝ) 2) ∧
      γ 0 = c.symm x ∧ chartVelocity c γ 0 = v ∧
      γ 1 = c.symm (F.endpoint τ x v) ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, γ t ∈ c.source := by
  let Γ := fun y => AtlasChart.connectionSymbol b c D (c.symm y)
  let z : E × E := (x,τ⁻¹ • v)
  have hz : z ∈ ball (x₀,0) F.r := hinit
  let Q (t : ℝ) := F.flow (τ*t) z
  let γ (t : ℝ) := c.symm (Q t).1
  have ht (t : ℝ) (h : t ∈ Ioo (-2:ℝ) 2) : τ*t ∈ Ioo (-F.δ) F.δ := by
    constructor <;> nlinarith [mul_lt_mul_of_pos_left h.1 hτ,mul_lt_mul_of_pos_left h.2 hτ]
  have hpos (t : ℝ) (h : t ∈ Ioo (-2:ℝ) 2) : (Q t).1 ∈ c.target :=
    F.mem_domain (ht t h) hz
  have hm (t : ℝ) (h : t ∈ Ioo (-2:ℝ) 2) : γ t ∈ c.source :=
    c.map_target (hpos t h)
  have hchart (t : ℝ) (h : t ∈ Ioo (-2:ℝ) 2) : c (γ t) = (Q t).1 :=
    c.right_inv (hpos t h)
  have hsQ : ContDiffOn ℝ ∞ Q (Ioo (-2:ℝ) 2) :=
    F.smooth.comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const).contDiffOn
      (fun t h => ⟨ht t h,hz⟩)
  have hs (t : ℝ) (h : t ∈ Ioo (-2:ℝ) 2) : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t := by
    have hQ := (contDiff_fst.comp_contDiffOn hsQ).contDiffAt (isOpen_Ioo.mem_nhds h)
    exact (contMDiffAt_symm_of_mem_maximalAtlas hc (hpos t h)).comp t hQ.contMDiffAt
  have hdQ (t : ℝ) (h : t ∈ Ioo (-2:ℝ) 2) :
      HasDerivAt Q (τ • spray Γ (Q t)) t := by
    have h' := F.derivative (ht t h) hz
    have hτt : HasDerivAt (fun s : ℝ => τ*s) τ t := by simpa using (hasDerivAt_id t).const_mul τ
    simpa [Q,Function.comp_def,ContinuousLinearMap.smulRight_apply] using
      h'.hasFDerivAt.comp_hasDerivAt t hτt
  have hvelocity (t : ℝ) (h : t ∈ Ioo (-2:ℝ) 2) : chartVelocity c γ t = τ • (Q t).2 := by
    have hd := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hdQ t h)
    have hd' : HasDerivAt (fun s => (Q s).1) (τ • (Q t).2) t := by
      simpa [spray,Function.comp_def] using hd
    have he : (fun s => c (γ s)) =ᶠ[𝓝 t] fun s => (Q s).1 := by
      filter_upwards [isOpen_Ioo.mem_nhds h] with s hs
      exact hchart s hs
    exact (chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc (hm t h)) (hs t h)).unique
      (hd'.congr_of_eventuallyEq he)
  have hRate (t : ℝ) (h : t ∈ Ioo (-2:ℝ) 2) :
      HasDerivAt (chartVelocity c γ)
      (-AtlasChart.connectionSymbol b c D (γ t) (chartVelocity c γ t) (chartVelocity c γ t)) t := by
    have hd := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hdQ t h)
    have hd' : HasDerivAt (fun s => (Q s).2) (τ • (-Γ (Q t).1 (Q t).2 (Q t).2)) t := by
      simpa [spray,Function.comp_def] using hd
    have hv := hd'.const_smul τ
    have e : chartVelocity c γ =ᶠ[𝓝 t] fun s => τ • (Q s).2 := by
      filter_upwards [isOpen_Ioo.mem_nhds h] with s hs
      exact hvelocity s hs
    rw [hvelocity t h]
    have hd'' := hv.congr_of_eventuallyEq e
    have heq : τ • (τ • (-Γ (Q t).1 (Q t).2 (Q t).2)) =
        -AtlasChart.connectionSymbol b c D (γ t) (τ • (Q t).2) (τ • (Q t).2) := by
      change _ = -Γ (Q t).1 _ _
      simp [smul_smul,smul_neg]
    exact heq ▸ hd''
  have hgeo : IsGeodesicOn D γ (Ioo (-2:ℝ) 2) := by
    refine ⟨fun t h => (hs t h).contMDiffWithinAt,?_⟩
    intro d hd t ht' hq
    have hh := chart_rate_transfer b c d hc hd D γ t (hs t ht') (hm t ht') hq (hRate t ht')
    rwa [AtlasChart.connectionSymbol_apply b d hd D hq] at hh
  have hQ0 : Q 0 = z := by simp [Q,F.zero_time hz]
  refine ⟨hgeo,?_,?_,?_,hm⟩
  · change γ 0 = c.symm x
    simp [γ,hQ0,z]
  · rw [hvelocity 0 (by norm_num),hQ0]
    simp [z,smul_smul,mul_inv_cancel₀ hτ.ne']
  · change γ 1 = c.symm (F.endpoint τ x v)
    simp [γ,Q,SprayFlow.endpoint,z]

/-- Existential form of the actual spray realization, for callers that do not
need the explicit smoothly parametrized curve. -/
theorem realize_geodesic (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (D : Conn)
    {x₀ : E} (F : SprayFlow (fun y => AtlasChart.connectionSymbol b c D (c.symm y)) c.target x₀)
    {τ : ℝ} (hτ : 0 < τ) (htime : 2*τ < F.δ)
    {x v : E} (hinit : (x,v) ∈ F.endpointDomain τ) :
    ∃ γ : ℝ → M, IsGeodesicOn D γ (Ioo (-2 : ℝ) 2) ∧
      γ 0 = c.symm x ∧ chartVelocity c γ 0 = v ∧
      γ 1 = c.symm (F.endpoint τ x v) ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, γ t ∈ c.source := by
  exact ⟨_,realize_geodesic_explicit b c hc D F hτ htime hinit⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
