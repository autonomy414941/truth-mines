module

public import DirectSCC.Flow.Pieces

/-! # Jacobi fields from the initial velocity at every parameter -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

namespace Geometry
variable (g : Geometry E M) {p : M} {v w : E} {s t r : ℝ}

abbrev leg (ξ : TM) (w : E) (s : ℝ) : TangentSpace I₀ (g.geo ξ s) :=
  (variationField (phaseVariation g.D g.reg (velocityCurve ξ w)) s : E)

/-- As in the proof of the core endpoint criterion, keep the full varying time. -/
lemma leg_spec (ξ : TM) (w : E) :
    IsJacobiOn g.D g.reg g.tor (g.geo ξ) (g.leg ξ w) (g.times ξ) ∧
    (g.leg ξ w 0 : E) = 0 ∧ (alongRate g.D (g.geo ξ) (g.leg ξ w) 0 : E) = w := by
  let β := velocityCurve ξ w
  have hv := phaseVariation_isVariation g.D g.reg β isOpen_univ (velocityCurve_smooth ξ w).contMDiffOn
  have hc := phaseVariation_center g.D g.reg ξ β (velocityCurve_zero ξ w) (mem_univ (0:ℝ))
  have hi := phaseVariation_initial_data g.D g.reg ξ β 0 w isOpen_univ (mem_univ _)
    (velocityCurve_zero ξ w) (velocityCurve_smooth ξ w).contMDiffOn (by
      dsimp only
      simp only [map_zero,zero_apply,sub_zero]
      let c := chartAt E ξ.1
      let X : E →L[ℝ] E := mvfderiv I₀ c ξ.1
      let v : E := ξ.2
      have e : (fun a => chartAt (E × E) ξ (β a)) =
          fun a => (c ξ.1,X (v + a • w)) :=
        funext fun a => tangent_chart_formula ξ (β a) (mem_chart_source E ξ.1)
      rw [e]
      have hd : HasDerivAt (fun a : ℝ => v + a • w) w 0 := by
        simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
      exact (hasDerivAt_const (0:ℝ) (c ξ.1)).prodMk (X.hasFDerivAt.comp_hasDerivAt 0 hd))
  refine ⟨?_,hi.1,?_⟩
  · unfold leg geo times
    rw [←hc.1,←hc.2]
    exact variation_isJacobi g.D g.reg g.tor hv
  · unfold leg geo
    rw [←hc.1]
    exact hi.2

lemma leg_eq {ξ : TM} (ht : t ∈ g.times ξ) (w : E) :
    (g.leg ξ w t : E) =
      mfderiv I₀ I₀ (g.exp ξ.1) (t • (ξ.2 : E)) (t • w : E) := by
  let β := velocityCurve ξ w
  let α := phaseVariation g.D g.reg β
  let v : E := ξ.2
  let X := fun a : ℝ => t • (v + a • w)
  have hv := phaseVariation_isVariation g.D g.reg β isOpen_univ (velocityCurve_smooth ξ w).contMDiffOn
  have hi : (t,0) ∈ phaseVariationDomain g.D g.reg β univ :=
    ⟨mem_univ _,by change t ∈ g.times (velocityCurve ξ w 0); rwa [velocityCurve_zero]⟩
  have hl : HasDerivAt X (t • w) 0 := by
    have hd : HasDerivAt (fun a : ℝ => v + a • w) w 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
    exact hd.const_smul t
  have hx : X 0 = t • v := by simp [X]
  have hs : ContMDiffAt I₀ I₀ ∞ (g.exp ξ.1) (X 0) := by
    rw [hx]
    exact fiberExponential_smoothAt g.D g.reg ξ.1 (g.line ht).1
  have hc : (fun a : ℝ => (t,a)) ⁻¹' phaseVariationDomain g.D g.reg β univ ∈ 𝓝 (0:ℝ) :=
    (hv.1.preimage (continuous_const.prodMk continuous_id)).mem_nhds hi
  have he : (fun a => α (t,a)) =ᶠ[𝓝 (0:ℝ)] (g.exp ξ.1) ∘ X := by
    filter_upwards [hc] with a ha
    exact (g.line (u := β a) (t := t) ha.2).2.symm
  refine (variationField_slice α t (hv.2.1.contMDiffAt (hv.1.mem_nhds hi))).trans ?_
  unfold curveVelocity
  rw [he.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := I₀),mfderiv_comp (0:ℝ)
    (hs.mdifferentiableAt (by simp)) hl.differentiableAt.mdifferentiableAt]
  have hX : (mfderiv 𝓘(ℝ,ℝ) I₀ X 0 (1:ℝ) : E) = t • w := by
    rw [mfderiv_eq_fderiv,hl.hasFDerivAt.fderiv]
    change (1:ℝ) • (t • w) = _
    exact one_smul ℝ _
  change mfderiv I₀ I₀ (g.exp ξ.1) (X 0) (mfderiv 𝓘(ℝ,ℝ) I₀ X 0 (1:ℝ)) = _
  rw [hX,hx]

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
