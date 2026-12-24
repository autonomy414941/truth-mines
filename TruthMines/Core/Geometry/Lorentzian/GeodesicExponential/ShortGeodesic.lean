module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.Intrinsic
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.EndpointPair
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Local two-point geodesic problem on the actual manifold

The joint endpoint inverse is constructed on an open neighborhood of
the diagonal. For every sufficiently nearby pair of manifold points it
selects an actual geodesic, and that path is unique among the short
initial data in the given chart neighborhood.
-/
@[expose] public noncomputable section
open Filter Set Metric Bundle
open scoped ContDiff Topology Manifold
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- Two actual affine geodesics staying in one chart and agreeing in
initial position and velocity agree throughout the connected parameter
interval. This uses the shared ODE uniqueness theorem. -/
theorem chart_geodesic_eqOn (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {a b s : ℝ} (hs : s ∈ Ioo a b) {γ η : ℝ → M}
    (hγ : IsGeodesicOn D γ (Ioo a b)) (hη : IsGeodesicOn D η (Ioo a b))
    (hγc : ∀ t ∈ Ioo a b, γ t ∈ c.source) (hηc : ∀ t ∈ Ioo a b, η t ∈ c.source)
    (hp : γ s = η s) (hv : chartVelocity c γ s = chartVelocity c η s) :
    EqOn γ η (Ioo a b) := by
  let B := Module.finBasis ℝ E
  let Γ := fun y => AtlasChart.connectionSymbol B c D (c.symm y)
  let Ω := (univ : Set ℝ) ×ˢ (c.target ×ˢ (univ : Set E))
  let V : ℝ × (E × E) → E × E := fun z => spray Γ z.2
  let phase (f : ℝ → M) (t : ℝ) := (c (f t),chartVelocity c f t)
  have hV : ContDiffOn ℝ 1 V Ω :=
    ((chartSpray_smooth B c hc D hreg).of_le (by simp)).comp
      contDiff_snd.contDiffOn (fun _ h => h.2)
  have hphase (f : ℝ → M) (hf : IsGeodesicOn D f (Ioo a b))
      (hfc : ∀ t ∈ Ioo a b, f t ∈ c.source) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (phase f) (V (t,phase f t)) t ∧ (t,phase f t) ∈ Ω := by
    have hpos := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc (hfc t ht))
      (hf.1.contMDiffAt (isOpen_Ioo.mem_nhds ht))
    have hvel := hf.2 c hc t ht (hfc t ht)
    rw [← AtlasChart.connectionSymbol_apply B c hc D (hfc t ht)] at hvel
    have hpos' : HasDerivAt (fun s => c (f s)) (chartVelocity c f t) t := hpos
    have hrate := HasDerivAt.prodMk hpos' hvel
    refine ⟨?_,trivial,c.map_source (hfc t ht),trivial⟩
    simpa [phase,V,spray,Γ,c.left_inv (hfc t ht)] using hrate
  have heq : EqOn (phase γ) (phase η) (Ioo a b) :=
    TruthMines.Core.Analysis.ODE.eqOn_of_hasDerivAt_Ioo
      (isOpen_univ.prod (c.open_target.prod isOpen_univ)) hV hs
      (hphase γ hγ hγc) (hphase η hη hηc) (by simp [phase,hp,hv])
  intro t ht
  exact c.injOn (hγc t ht) (hηc t ht) (congrArg Prod.fst (heq ht))

/-- The local two-point boundary-value problem for a smooth tangent
connection. The open set of short initial data is furnished by the
joint endpoint inverse; uniqueness is for geodesics in the chosen
chart with that initial data neighborhood. This is not a global
convexity or geodesic completeness assertion. -/
theorem short_geodesic_bvp (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (p : M) :
    ∃ (c : OpenPartialHomeomorph M E) (W : Set M)
      (e : OpenPartialHomeomorph (E × E) (E × E)),
      c ∈ IsManifold.maximalAtlas I₀ ∞ M ∧ p ∈ W ∧ IsOpen W ∧ W ⊆ c.source ∧
      (c p,0) ∈ e.source ∧ ContDiffOn ℝ ∞ (e.symm : E × E → E × E) e.target ∧
      ∀ x ∈ W, ∀ y ∈ W,
        (c x,c y) ∈ e.target ∧
        ∃ γ : ℝ → M, IsGeodesicOn D γ (Ioo (-2:ℝ) 2) ∧ γ 0 = x ∧ γ 1 = y ∧
          chartVelocity c γ 0 = (e.symm (c x,c y)).2 ∧
          (c x,chartVelocity c γ 0) ∈ e.source ∧
          (∀ t ∈ Ioo (-2:ℝ) 2, γ t ∈ c.source) ∧
          ∀ η : ℝ → M, IsGeodesicOn D η (Ioo (-2:ℝ) 2) → η 0 = x → η 1 = y →
            (c x,chartVelocity c η 0) ∈ e.source →
            (∀ t ∈ Ioo (-2:ℝ) 2, η t ∈ c.source) → EqOn η γ (Ioo (-2:ℝ) 2) := by
  let B := Module.finBasis ℝ E
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source E p
  let Γ := fun y => AtlasChart.connectionSymbol B c D (c.symm y)
  have hSpray : ContDiffOn ℝ ∞ (spray Γ) (c.target ×ˢ (univ : Set E)) := chartSpray_smooth B c hc D hreg
  obtain ⟨F⟩ := exists_sprayFlow c.open_target hSpray (c.map_source hp)
  let τ := F.δ/4
  have hτ : 0 < τ := by dsimp [τ]; linarith [F.δ_pos]
  have htime : 2*τ < F.δ := by dsimp [τ]; linarith [F.δ_pos]
  have ht : τ ∈ Ioo (-F.δ) F.δ := ⟨by linarith [F.δ_pos],by linarith⟩
  obtain ⟨e,he,h0,htgt,hsub,_,hinv⟩ :=
    F.endpointPair_local_diffeomorphism c.open_target hSpray ht hτ.ne'
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp e.open_target (c p,c p) htgt
  let W := c.source ∩ c ⁻¹' ball (c p) r
  have hW : IsOpen W := c.isOpen_inter_preimage isOpen_ball
  have hWp : p ∈ W := ⟨hp,mem_ball_self hr⟩
  refine ⟨c,W,e,hc,hWp,hW,fun _ h => h.1,h0,hinv,?_⟩
  intro x hx y hy
  have hq : (c x,c y) ∈ e.target := hrsub (by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hx.2,hy.2⟩)
  let z := e.symm (c x,c y)
  have hz : z ∈ e.source := e.map_target hq
  have hpair : F.endpointPair τ z = (c x,c y) := by rw [←he,e.right_inv hq]
  have hz1 : z.1 = c x := congrArg Prod.fst hpair
  have hz2 : F.endpoint τ z.1 z.2 = c y := congrArg Prod.snd hpair
  obtain ⟨γ,hγ,hγ0,hγv,hγ1,hγc⟩ :=
    realize_geodesic B c hc D F hτ htime (hsub hz)
  change γ 0 = c.symm z.1 at hγ0
  change chartVelocity c γ 0 = z.2 at hγv
  change γ 1 = c.symm (F.endpoint τ z.1 z.2) at hγ1
  rw [hz1,c.left_inv hx.1] at hγ0
  rw [hz2,c.left_inv hy.1] at hγ1
  refine ⟨hq,γ,hγ,hγ0,hγ1,hγv,?_,hγc,?_⟩
  · rw [hγv,←hz1]
    exact hz
  intro η hη hη0 hη1 hw hηc
  let w : E × E := (c x,chartVelocity c η 0)
  have hw' : w ∈ e.source := hw
  obtain ⟨η',hη',hη'0,hη'v,hη'1,hη'c⟩ :=
    realize_geodesic B c hc D F hτ htime (hsub hw')
  change η' 0 = c.symm w.1 at hη'0
  change chartVelocity c η' 0 = w.2 at hη'v
  change η' 1 = c.symm (F.endpoint τ w.1 w.2) at hη'1
  have hs0 : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by norm_num
  have hs1 : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by norm_num
  have hη'0' : η' 0 = x := hη'0.trans (c.left_inv hx.1)
  have hEq := chart_geodesic_eqOn D hreg c hc hs0 hη hη' hηc hη'c
    (hη0.trans hη'0'.symm) hη'v.symm
  have hEnd : c.symm (F.endpoint τ w.1 w.2) = y :=
    hη'1.symm.trans ((hEq hs1).symm.trans hη1)
  have hEndMem : F.endpoint τ w.1 w.2 ∈ c.target := F.mem_domain ht (hsub hw')
  have hEnd' : F.endpoint τ w.1 w.2 = c y := by
    rw [← c.right_inv hEndMem,hEnd]
  have hew : e w = (c x,c y) := by
    rw [show e w = F.endpointPair τ w from congrFun he w]
    exact Prod.ext rfl hEnd'
  have hwz : w = z := e.injOn hw' hz (hew.trans (e.right_inv hq).symm)
  have hvel : chartVelocity c η 0 = chartVelocity c γ 0 :=
    (congrArg Prod.snd hwz).trans hγv.symm
  exact chart_geodesic_eqOn D hreg c hc hs0 hη hγ hηc hγc (hη0.trans hγ0.symm) hvel

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
