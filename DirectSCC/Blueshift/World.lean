module

public import DirectSCC.Flow.Terminal

/-! # The signed squared separation on a convex normal region -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow
open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2


variable (g : Geometry E M) {p : M} {v w : E} {s t r : ℝ}


open AtlasChart
variable (R : ConvexNormalRegion g.D) {q : M}

def world (p q : M) : ℝ :=
  energy (g.mat R.chart (R.chart p)) (R.family.endpoints.symm (R.chart p,R.chart q)).2

omit [T2Space M] in
lemma world_at (hp : p ∈ R.region) :
    ∃ N : NormalChartAt g.G p, N.connection = g.D ∧ N.exp.target = R.region ∧
      ∀ (q : M) (hq : q ∈ R.region), world g R p q = energy (E := E) (g.G.form p) (N.exp.symm q) ∧
        (R.normalVector (⟨p,hp⟩,⟨q,hq⟩)).2 = (N.exp.symm q : E) := by
  obtain ⟨N,hN,he,hc⟩ := R.family.normalChart g.G g.met g.tor R.atlas
    R.open_domain R.domain_subset hp
  refine ⟨N,hN,he,fun y hy => ?_⟩
  have h := hc y hy
  change mfderiv I₀ I₀ R.chart p (N.exp.symm y) =
    (R.family.endpoints.symm (R.chart p, R.chart y)).2 at h
  constructor
  · rw [world,← h]
    unfold energy
    rw [g.metric_coord R.atlas (R.chart_mem hp)]
    rfl
  · change mfderiv I₀ I₀ R.chart.symm (R.chart p)
      (R.family.endpoints.symm (R.chart p, R.chart y)).2 = _
    rw [←h]
    have cMD : R.chart.MDifferentiable I₀ I₀ :=
      ⟨fun q hq => (contMDiffAt_of_mem_maximalAtlas R.atlas hq).mdifferentiableAt
        (by simp) |>.mdifferentiableWithinAt,
        fun q hq => (contMDiffAt_symm_of_mem_maximalAtlas R.atlas hq).mdifferentiableAt
          (by simp) |>.mdifferentiableWithinAt⟩
    exact (cMD.mfderiv (R.chart_mem hp)).left_inv _

lemma world_on (u : TM) (hs : s ∈ g.times u) (ht : t ∈ g.times u)
    (hin : MapsTo (g.geo u) (uIcc s t) R.region) :
    world g R (g.geo u s) (g.geo u t) =
      (t-s)^2 * energy (E := E) (g.G.form u.1) u.2 := by
  obtain ⟨N,hd,he,h⟩ := world_at g R (hin left_mem_uIcc)
  rw [(h _ (hin right_mem_uIcc)).1]
  have hu := (geodesicTimeDomain_interval g.D g.reg u).uIcc_subset hs ht
  rw [g.backwards hs N hd isPreconnected_uIcc left_mem_uIcc hu (he.symm ▸ hin) right_mem_uIcc]
  unfold energy
  simp only [map_smul,smul_apply,smul_eq_mul]
  erw [g.energy hs]
  ring!

lemma world_flip (hp : p ∈ R.region) (hq : q ∈ R.region) :
    world g R p q = world g R q p := by
  obtain ⟨N,hd,he,_⟩ := world_at g R hp
  let v : E := N.exp.symm q
  let u : TM := TotalSpace.mk' E p v
  have hv : v ∈ N.exp.source := N.exp.map_target (he.symm ▸ hq)
  have h0 : g.geo u 0 = p := g.base_eq u
  have h1 : g.geo u 1 = q := (g.normal_eq N hd hv).trans (N.exp.right_inv (he.symm ▸ hq))
  have ht : 1 ∈ g.times u := g.normal_mem N hd hv
  have hi : MapsTo (g.geo u) (uIcc 0 1) R.region := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    rw [←(g.line (g.times_between (g.time0 u) ht hs)).2]
    change g.exp p (s • v) ∈ R.region
    rw [g.normal_eq N hd (N.radial_mem hv hs),←he]
    exact N.exp.map_source (N.radial_mem hv hs)
  have ha := world_on g R u (g.time0 u) ht hi
  have hb := world_on g R u ht (g.time0 u) (uIcc_comm (1:ℝ) 0 ▸ hi)
  rw [h0,h1] at ha hb
  rw [ha,hb]
  ring

omit [T2Space M] in
lemma world_smooth {x y : ℝ → M} (hx : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ x 0)
    (hy : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ y 0) (hp : x 0 ∈ R.region) (hq : y 0 ∈ R.region) :
    DifferentiableAt ℝ (fun a : ℝ × ℝ => world g R (x a.1) (y a.2)) (0,0) := by
  have cx := ((contMDiffAt_of_mem_maximalAtlas R.atlas (R.chart_mem hp)).comp _ hx).contDiffAt
  have cy := ((contMDiffAt_of_mem_maximalAtlas R.atlas (R.chart_mem hq)).comp _ hy).contDiffAt
  have hz : (R.chart (x 0),R.chart (y 0)) ∈ R.family.endpoints.target :=
    R.family.target_eq.symm ▸ ⟨R.coordinates_mem hp,R.coordinates_mem hq⟩
  have hl := R.family.smooth_inverse.contDiffAt (R.family.endpoints.open_target.mem_nhds hz)
  have hm := (metricInChart_smooth g.G.toPseudoRiemannianMetric _ R.atlas).contDiffAt
    (R.chart.open_target.mem_nhds (R.chart.map_source (R.chart_mem hp)))
  have ca : ContDiffAt ℝ ∞ (fun a : ℝ × ℝ => R.chart (x a.1)) (0,0) :=
    by exact cx.comp ((0,0) : ℝ × ℝ) (f := Prod.fst) contDiffAt_fst
  have cb : ContDiffAt ℝ ∞ (fun a : ℝ × ℝ => R.chart (y a.2)) (0,0) :=
    by exact cy.comp ((0,0) : ℝ × ℝ) (f := Prod.snd) contDiffAt_snd
  have cv := (hl.comp ((0,0) : ℝ × ℝ) (ca.prodMk cb)).snd
  exact (contDiffAt_const.mul (((hm.comp (f := fun a : ℝ × ℝ => R.chart (x a.1)) (0,0) ca).clm_apply cv).clm_apply cv).neg).differentiableAt
    (by simp)

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
