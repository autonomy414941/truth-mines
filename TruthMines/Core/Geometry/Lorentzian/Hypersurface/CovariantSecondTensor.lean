module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.CovariantSecondForm

/-! # Native covariant two-form derivative and its coordinate contraction

The arbitrary-extension derivative previously proved on an adapted
chart is a genuine tensor on every smooth manifold chart, including a
manifold carrying initial data but not yet embedded in spacetime.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking
variable {X S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Bilin" => (X →L[ℝ] X →L[ℝ] ℝ)
local notation "ConnS" => CovariantDerivative Iₛ X (TangentSpace Iₛ : S → Type _)

/-- The actual derivative on coordinate-constant tangent fields in any
genuine chart, with the ordinary derivative of the chart bilinear map. -/
theorem covariantSecondFormAt_chart_field (c : OpenPartialHomeomorph S X)
    (hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (C : ConnS) (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (s : S) (hs : s ∈ c.source) (a b w : X) :
    covariantSecondFormAt C K s (AtlasChart.field c a s) (AtlasChart.field c b s)
      (AtlasChart.field c w s) =
      fderiv ℝ (bilinearInChart c K) (c s) a b w -
      K s (AtlasChart.field c (AtlasChart.connectionSymbol (Module.finBasis ℝ X) c C s b a) s)
        (AtlasChart.field c w s) -
      K s (AtlasChart.field c b s)
        (AtlasChart.field c (AtlasChart.connectionSymbol (Module.finBasis ℝ X) c C s w a) s) := by
  rw [← covariantSecondForm_eqAt c hc K C smoothK s hs _ _ _
    (AtlasChart.field_mdifferentiable c hc b hs) (AtlasChart.field_mdifferentiable c hc w hs),
    covariantSecondForm_chart c hc K C s hs]
  let B := bilinearInChart c K
  let y := c s
  have hB := (bilinearInChart_smooth c hc K smoothK).contDiffAt
    (c.open_target.mem_nhds (c.map_source hs))
  have hb : HasFDerivAt (fun _ : X => b) (0 : X →L[ℝ] X) y := hasFDerivAt_const _ _
  have hw : HasFDerivAt (fun _ : X => w) (0 : X →L[ℝ] X) y := hasFDerivAt_const _ _
  have h := (((hB.differentiableAt (by simp)).hasFDerivAt.clm_apply hb).clm_apply hw)
  change fderiv ℝ (fun t => B t b w) y a - _ - _ = fderiv ℝ B y a b w - _ - _
  rw [h.fderiv]
  simp [B,y]

/-- The genuine covariant derivative on arbitrary native tangent values,
again in an actual chart, rather than on abstract coordinate indices. -/
theorem covariantSecondFormAt_chart (c : OpenPartialHomeomorph S X)
    (hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (C : ConnS) (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (s : S) (hs : s ∈ c.source) (u v w : TangentSpace Iₛ s) :
    let J := mfderiv Iₛ Iₛ c s
    let Γ := AtlasChart.connectionSymbol (Module.finBasis ℝ X) c C s
    covariantSecondFormAt C K s u v w =
      fderiv ℝ (bilinearInChart c K) (c s) (J u) (J v) (J w) -
        K s (AtlasChart.field c (Γ (J v) (J u)) s) w -
        K s v (AtlasChart.field c (Γ (J w) (J u)) s) := by
  have eq (x : TangentSpace Iₛ s) : AtlasChart.field c (mfderiv Iₛ Iₛ c s x) s = x :=
    (AtlasChart.deriv_invertible c hc hs).inverse_apply_self x
  simpa only [eq] using covariantSecondFormAt_chart_field c hc K C smoothK s hs
    (mfderiv Iₛ Iₛ c s u) (mfderiv Iₛ Iₛ c s v) (mfderiv Iₛ Iₛ c s w)

/-- For a fixed final tangent value, the first two slots of the native
covariant derivative form an ordinary bilinear map. This is the tensor
whose inverse-Gram contraction gives the divergence of the second form. -/
def covariantSecondFormBilinear (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (C : ConnS) (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (s : S) (w : TangentSpace Iₛ s) :
    TangentSpace Iₛ s →ₗ[ℝ] TangentSpace Iₛ s →ₗ[ℝ] ℝ := by
  let c := chartAt X s
  have hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S := IsManifold.chart_mem_maximalAtlas _
  have hs : s ∈ c.source := mem_chart_source X s
  have form := covariantSecondFormAt_chart c hc K C smoothK s hs
  have fieldAdd (x y : X) : AtlasChart.field c (x+y) s =
      AtlasChart.field c x s + AtlasChart.field c y s := by
    change (mfderiv Iₛ Iₛ c s).inverse (x+y) = _
    exact map_add _ _ _
  have fieldSmul (r : ℝ) (x : X) : AtlasChart.field c (r • x) s =
      r • AtlasChart.field c x s := by
    change (mfderiv Iₛ Iₛ c s).inverse (r • x) = _
    exact map_smul _ _ _
  refine { toFun := fun u =>
              { toFun := fun v => covariantSecondFormAt C K s u v w
                map_add' := ?_
                map_smul' := ?_ }
           map_add' := ?_
           map_smul' := ?_ }
  · intro v v'
    simp only [form,fieldAdd,map_add,add_apply]
    ring
  · intro r v
    simp only [form,fieldSmul,map_smul,smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  · intro u u'
    ext v
    simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,form,fieldAdd,map_add,add_apply]
    ring
  · intro r u
    ext v
    simp only [LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,form,fieldSmul,map_smul,
      smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

end TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking
