module

public import DirectSCC.Blueshift.Variation

/-! # Orientation of a perturbed causal chord -/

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

def orient (z : R.region × R.region) : ℝ :=
  g.G.form (R.normalVector z).1 (g.T.field (R.normalVector z).1) (R.normalVector z).2

omit [T2Space M] in
lemma orient_cont : Continuous (orient g R) := by
  have cp := (FiberBundle.continuous_proj E (TangentSpace I₀ : M → Type _)).comp
    R.normalVector_continuous
  exact g.G.toPseudoRiemannianMetric.continuous_pair cp
    (g.T.continuous.comp cp) R.normalVector_continuous

omit [T2Space M] in
lemma oriented_causal {z : R.region × R.region}
    (ho : orient g R z < 0) (hw : 0 < world g R z.1.1 z.2.1) :
    g.T.Causal z.1.1 z.2.1 := by
  refine ambient g g.T ((R.causalPairs_iff g.T g.met g.tor z).mp ⟨?_,ho.le⟩)
  rcases z with ⟨⟨p,hp⟩,⟨q,hq⟩⟩
  obtain ⟨N,_,_,h⟩ := world_at g R hp
  change 0 < world g R p q at hw
  rw [(h q hq).1] at hw
  have ht := neg_pos.mp (pos_of_mul_pos_right hw (by norm_num : (0:ℝ) ≤ 2⁻¹))
  rw [R.normalVector_base,(h q hq).2]
  exact ht.le

omit [T2Space M] in
lemma stays_oriented (hx : ContinuousAt x 0) (hy : ContinuousAt y 0)
    (hp : x 0 ∈ R.region) (hq : y 0 ∈ R.region)
    (ho : orient g R (⟨x 0,hp⟩,⟨y 0,hq⟩) < 0) :
    ∀ᶠ a in 𝓝 0, 0 < world g R (x a) (y a) → g.T.Causal (x a) (y a) := by
  let U := {z | orient g R z < 0}
  have hU : IsOpen U := isOpen_lt (orient_cont g R) continuous_const
  let k := fun z : R.region × R.region => (z.1.1,z.2.1)
  have hk : IsOpenMap k :=
    R.isOpen_region.isOpenMap_subtype_val.prodMap R.isOpen_region.isOpenMap_subtype_val
  have h : (x 0,y 0) ∈ k '' U := ⟨(⟨x 0,hp⟩,⟨y 0,hq⟩),ho,rfl⟩
  filter_upwards [(hx.prodMk hy).eventually ((hk _ hU).eventually_mem h)] with a ha
  obtain ⟨z,hz,he⟩ := ha
  have hp' := congrArg Prod.fst he
  have hq' := congrArg Prod.snd he
  change z.1.1 = x a at hp'
  change z.2.1 = y a at hq'
  rw [←hp',←hq']
  exact oriented_causal g R hz

def forward (u : TM) := g.G.FutureCausalAt (g.T.field u.1) u.2 ∧ u.2 ≠ 0

lemma forward_phase (hu : forward g u) (ht : t ∈ g.times u) :
    g.G.FutureCausalAt (g.T.field (g.geo u t)) (g.phase t u).2 ∧ (g.phase t u).2 ≠ 0 := by
  have h := geodesic_future_causal g.D g.reg g.T g.met u hu.1 hu.2 ht
  rw [g.rate_eq ht] at h
  exact h

lemma forward_neg (hu : forward g u) (ht : t ∈ g.times u) :
    g.G.form (g.geo u t) (g.T.field (g.geo u t)) (g.phase t u).2 < 0 := by
  have h := forward_phase g hu ht
  exact g.G.pair_neg_of_future (g.T.timelike _) (g.T.timelike _) (g.T.timelike _) h.1 h.2

lemma along_negative (hu : forward g u) (hs : s ∈ g.times u) (ht : t ∈ g.times u)
    (hst : s < t) (hin : MapsTo (g.geo u) (uIcc s t) R.region) :
    orient g R (⟨g.geo u s,hin left_mem_uIcc⟩, ⟨g.geo u t,hin right_mem_uIcc⟩) < 0 := by
  obtain ⟨N,hd,hN,h⟩ := world_at g R (hin left_mem_uIcc)
  have hj := (geodesicTimeDomain_interval g.D g.reg u).uIcc_subset hs ht
  have hv := g.backwards hs N hd isPreconnected_uIcc left_mem_uIcc hj
    (hN.symm ▸ hin) right_mem_uIcc
  unfold orient
  rw [R.normalVector_base,(h _ (hin right_mem_uIcc)).2,hv]
  change g.G.form (g.geo u s) (g.T.field (g.geo u s)) ((t-s) • (g.phase s u).2) < 0
  rw [map_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hst) (forward_neg g hu hs)

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
