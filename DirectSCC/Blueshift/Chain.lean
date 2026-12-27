module

public import DirectSCC.Blueshift.Oriented

/-! # Propagation of a strict first variation across a junction -/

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

def advance (u : TM) (s t : ℝ) : Prop :=
  ∀ (x y : ℝ → M), ContMDiffAt Iᵣ I₀ ∞ x 0 → ContMDiffAt Iᵣ I₀ ∞ y 0 →
    x 0 = g.geo u s → y 0 = g.geo u t →
    mom g u t (curveVelocity (I := I₀) y 0) < mom g u s (curveVelocity (I := I₀) x 0) →
    ∀ᶠ a in 𝓝[>] 0, g.T.Causal (x a) (y a)

lemma advance_small (hu : forward g u) (hs : s ∈ g.times u) (ht : t ∈ g.times u)
    (hst : s < t) (hin : MapsTo (g.geo u) (uIcc s t) R.region) :
    advance g u s t := by
  intro x y hx hy he hf hgap
  have hp : x 0 ∈ R.region := he.symm ▸ hin left_mem_uIcc
  have hq : y 0 ∈ R.region := hf.symm ▸ hin right_mem_uIcc
  have ho : orient g R (⟨x 0,hp⟩,⟨y 0,hq⟩) < 0 := by
    have ha : (⟨x 0,hp⟩ : R.region) = ⟨g.geo u s,hin left_mem_uIcc⟩ := Subtype.ext he
    have hb : (⟨y 0,hq⟩ : R.region) = ⟨g.geo u t,hin right_mem_uIcc⟩ := Subtype.ext hf
    rw [ha,hb]
    exact along_negative g R hu hs ht hst hin
  have hr := two_rate g R hs ht hin hx hy he hf
  have hi := increase hr (mul_pos (sub_pos.mpr hst) (sub_pos.mpr hgap))
  have hz : 0 ≤ world g R (x 0) (y 0) := by
    rw [he,hf,world_on g R u hs ht hin]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (neg_nonneg.mpr hu.1.1))
  have ha := stays_oriented g R hx.continuousAt hy.continuousAt hp hq ho
  filter_upwards [hi, ha.filter_mono nhdsWithin_le_nhds] with a hai hb
  exact hb (hz.trans_lt hai)

include g in
lemma tangent_curve (p : M) (w : E) :
    ∃ z : ℝ → M, ContMDiffAt Iᵣ I₀ ∞ z 0 ∧ z 0 = p ∧ (curveVelocity (I := I₀) z 0 : E) = w := by
  let ξ : TM := TotalSpace.mk' E p w
  refine ⟨g.geo ξ,(maximalGeodesic_spec g.D g.reg ξ).1.1.contMDiffAt
    ((geodesicTimeDomain_open g.D g.reg ξ).mem_nhds (g.time0 ξ)),g.base_eq ξ,?_⟩
  exact (g.rate_eq (g.time0 ξ)).trans (congrArg (fun x : TM => (x.2 : E))
    ((maximalGeodesicFlow g.D g.reg).initial ξ))

lemma advance_join (hu : forward g u) (hr : r ∈ g.times u)
    (ha : advance g u s r) (hb : advance g u r t) : advance g u s t := by
  intro x y hx hy he hf hgap
  obtain ⟨c,hc,hc'⟩ := exists_between hgap
  let a : E := g.T.field (g.geo u r)
  have hneg : mom g u r a < 0 := by
    unfold mom
    rw [g.G.symmetric]
    exact forward_neg g hu hr
  obtain ⟨z,hz,hp,hv⟩ := tangent_curve g (g.geo u r) ((c / mom g u r a) • a)
  have h : mom g u r (curveVelocity (I := I₀) z 0) = c := by
    rw [hv]
    change g.G.form (g.geo u r) (g.phase r u).2 ((c / mom g u r a) • a) = c
    rw [map_smul,smul_eq_mul]
    exact div_mul_cancel₀ _ hneg.ne
  filter_upwards [ha x z hx hz he hp (h.trans_lt hc'),hb z y hz hy hp hf
    (hc.trans_eq h.symm)] with d hl hh
  exact Relation.ReflTransGen.trans hl hh

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
