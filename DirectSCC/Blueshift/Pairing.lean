module

public import DirectSCC.Blueshift.World

/-! # First variation at a moving endpoint, including a null chord -/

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


variable (R : ConvexNormalRegion g.D) {u : TangentBundle 𝓘(ℝ,E) M} {x y : ℝ → M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

omit [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
lemma coord_rate {c : OpenPartialHomeomorph M E}
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (hx : ContMDiffAt Iᵣ I₀ ∞ x t)
    (hp : x t ∈ c.source) : HasDerivAt ((c : M → E) ∘ x)
    (mfderiv I₀ I₀ c (x t) (curveVelocity (I := I₀) x t) : E) t := by
  have hd := ((contMDiffAt_of_mem_maximalAtlas hc hp).comp _ hx).contDiffAt.differentiableAt
    (by simp)
  have he := mfderiv_comp t ((contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt
    (by simp)) (hx.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  unfold curveVelocity
  have hh := hd.hasFDerivAt.hasDerivAt
  exact hh.congr_deriv (DFunLike.congr_fun he (1 : ℝ))

abbrev mom (u : TM) (t : ℝ) (v : E) := g.G.form (g.geo u t) (g.phase t u).2 v

lemma log_rate (hs : s ∈ g.times u) (ht : t ∈ g.times u)
    (N : NormalChartAt g.G (g.geo u s)) (hd : N.connection = g.D)
    (he : N.exp.symm (g.geo u t) = (t-s) • ((g.phase s u).2 : E))
    (hy : g.geo u t ∈ N.exp.target) :
    mfderiv I₀ I₀ N.exp.symm (g.geo u t) (g.phase t u).2 = ((g.phase s u).2 : E) := by
  have hc := (maximalGeodesic_spec g.D g.reg u).1.1.contMDiffAt
    ((geodesicTimeDomain_open g.D g.reg u).mem_nhds ht)
  let v : E := (g.phase s u).2
  let P : ℝ → E := fun z : ℝ => (z-s) • v
  have hp : HasDerivAt P ((g.phase s u).2 : E) t := by
    simpa only [P,one_smul] using ((hasDerivAt_id' t).sub_const s).smul_const v
  have hn : P t ∈ N.exp.source := by
    change (t-s) • v ∈ N.exp.source
    erw [←he]
    exact N.exp.map_target hy
  have heq : N.exp.symm ∘ g.geo u =ᶠ[𝓝 t] P := by
    filter_upwards [(geodesicTimeDomain_open g.D g.reg u).mem_nhds ht,
      hp.continuousAt.preimage_mem_nhds (N.exp.open_source.mem_nhds hn)] with r hr hh
    have hu := (g.normal_eq N hd hh).symm.trans (g.from_later hs hr)
    change N.exp.symm (g.geo u r) = P r
    rw [←hu,N.exp.left_inv hh]
  have hl := ((coord_rate N.atlas hc hy).congr_of_eventuallyEq heq.symm).unique hp
  rw [g.rate_eq ht] at hl
  exact hl

lemma world_rate (hs : s ∈ g.times u) (ht : t ∈ g.times u)
    (hin : MapsTo (g.geo u) (uIcc s t) R.region)
    (hy : ContMDiffAt Iᵣ I₀ ∞ y 0) (he : y 0 = g.geo u t) :
    HasDerivAt (fun a => world g R (g.geo u s) (y a))
      (-(t-s) * mom g u t (curveVelocity (I := I₀) y 0)) 0 := by
  obtain ⟨N,hd,hN,h⟩ := world_at g R (hin left_mem_uIcc)
  have hj := (geodesicTimeDomain_interval g.D g.reg u).uIcc_subset hs ht
  have hp : g.geo u t ∈ N.exp.target := hN.symm ▸ hin right_mem_uIcc
  have hn : y 0 ∈ R.region := he.symm ▸ hin right_mem_uIcc
  have hv := g.backwards hs N hd isPreconnected_uIcc left_mem_uIcc hj
    (hN.symm ▸ hin) right_mem_uIcc
  have hh := coord_rate N.atlas hy (show y 0 ∈ N.exp.target from hN.symm ▸ hn)
  have hw := (energy_deriv (E := E) (A := (g.G.form (g.geo u s) : Form E))
    (g.G.symmetric _) _).comp_hasDerivAt 0 hh
  have hi : (fun a => world g R (g.geo u s) (y a)) =ᶠ[𝓝 0]
      energy (E := E) (g.G.form (g.geo u s)) ∘ (N.exp.symm ∘ y) := by
    filter_upwards [hy.continuousAt.eventually (R.isOpen_region.eventually_mem hn)] with a ha
    exact (h _ ha).1
  refine (hw.congr_of_eventuallyEq hi).congr_deriv ?_
  simp only [comp_apply,neg_apply]
  generalize (curveVelocity (I := I₀) y 0 : E) = w
  rw [he]
  have hg := g.metric_coord N.atlas hp ((g.phase t u).2 : E) w
  erw [log_rate g hs ht N hd hv hp] at hg
  have ha := g.metric_normal N (N.exp.map_target hp)
  erw [←ha,hv]
  unfold mom
  erw [←hg,hv]
  simp only [map_smul,smul_apply,smul_eq_mul,neg_mul]

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
