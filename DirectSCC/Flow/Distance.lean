module

public import DirectSCC.Flow.Pieces

/-! # Attained real time separation with affine unit interval -/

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

open scoped ENNReal

def GH := g.T.StronglyCausal ∧ ∀ p q : M, IsCompact (g.T.causalDiamond p q)
def dist (p q : M) := (timeSeparation g.T p q).toReal
variable {q : M}

lemma dist_cont (h : g.GH) (p : M) : Continuous (g.dist p) :=
  (globallyHyperbolic_realDistance_continuous h.1 h.2).comp
    (continuous_const.prodMk continuous_id)

omit [T2Space M] in
lemma dist_of_pos (hd : 0 < g.dist p q) : g.T.Causal p q := by
  by_contra h
  unfold dist at hd
  rw [timeSeparation_of_not_causal h,ENNReal.toReal_zero] at hd
  exact lt_irrefl _ hd

lemma chain_le_dist (h : g.GH) (P : g.T.CausalChainWithin univ p q) :
    P.length ≤ g.dist p q := by
  have he := ENNReal.toReal_mono (globallyHyperbolic_timeSeparation_finite h.1 h.2 p q)
    (length_le_timeSeparation P)
  rwa [ENNReal.toReal_ofReal P.length_nonneg] at he

omit [T2Space M] in
lemma dist_le {a : ℝ} (ha : 0 ≤ a)
    (hm : ∀ P : g.T.CausalChainWithin univ p q, P.length ≤ a) : g.dist p q ≤ a := by
  have hb : timeSeparation g.T p q ≤ ENNReal.ofReal a := by
    apply sSup_le
    rintro l ⟨P,rfl⟩
    exact ENNReal.ofReal_le_ofReal (hm P)
  exact ENNReal.toReal_le_of_le_ofReal ha hb

lemma optimal_dist (h : g.GH) {ξ : TM} (ho : g.Optimal ξ) :
    g.dist ξ.1 (g.geo ξ 1) = g.len ξ := by
  apply le_antisymm (g.dist_le (Real.sqrt_nonneg _) ho.upper)
  obtain ⟨P,hP⟩ := g.path ho.future (g.time0 _) ho.one zero_lt_one (g.base_eq ξ) rfl
  have hm := g.chain_le_dist h P
  rwa [hP,sub_zero,one_mul] at hm

lemma max_piece (h : g.GH) (hd : 0 < g.dist p q) :
    ∃ c : SmoothCurvePiece I₀ p q,
      c.IsFutureCausal g.T ∧ c.IsAffineGeodesic g.D ∧ c.properTime g.G = g.dist p q := by
  obtain ⟨P,hP,hm⟩ := global_chain_maximum h.1 g.reg g.met g.tor
    (g.dist_of_pos hd) (h.2 p q)
  have he := le_antisymm (g.chain_le_dist h P) (g.dist_le P.length_nonneg hm)
  rcases maximal_affine_chain_single g.reg g.met g.tor P hP hm with hh | ⟨c,hc,hg,hl⟩
  · exact ((lt_of_lt_of_eq hd he.symm).ne hh.2.symm).elim
  · exact ⟨c,hc,hg,hl.trans he⟩

lemma unit_max_piece (h : g.GH) (hd : 0 < g.dist p q) :
    ∃ c : SmoothCurvePiece I₀ p q,
      c.IsFutureTimelike g.T ∧ c.IsAffineGeodesic g.D ∧ c.properTime g.G = g.dist p q ∧
      c.start = 0 ∧ c.finish = 1 := by
  obtain ⟨c,hc,hg,hl⟩ := g.max_piece h hd
  let a := c.finish - c.start
  have ha := sub_pos.mpr c.ordered
  let d := c.affineReparam a c.start ha
  have hdC : d.IsFutureCausal g.T := c.affineReparam_causal hc _ _ ha
  have hdG : d.IsAffineGeodesic g.D := c.affineReparam_geodesic hg _ _ ha
  have hdL : d.properTime g.G = g.dist p q := (c.affineReparam_properTime a c.start ha).trans hl
  exact ⟨d,d.timelike_of_affine_positive_length g.met hdG hdC (hdL.symm ▸ hd),hdG,hdL,
    by simp [d,SmoothCurvePiece.affineReparam],div_self ha.ne'⟩

lemma exists_optimal (h : g.GH) (hd : 0 < g.dist p q) :
    ∃ v : E, g.Optimal (TotalSpace.mk' E p v) ∧ g.exp p v = q := by
  obtain ⟨c,hc,hg,hl,h0,h1⟩ := g.unit_max_piece h hd
  let v : E := curveVelocity (I := I₀) c.curve c.start
  have hp := c.start_eq
  have hq := c.finish_eq
  have ht : g.T.FutureTimelikeAt p v := by
    let V : M → Prop := fun x => g.T.FutureTimelikeAt x v
    change V p
    rw [←hp]
    exact hc.2 _ (left_mem_Icc.mpr c.ordered.le)
  have hi : tangentLift (E := E) c.curve 0 = TotalSpace.mk' E p v := by
    rw [←h0]
    exact TotalSpace.ext hp (heq_of_eq (rfl : v = v))
  have he : speed (E := E) (g.G.form p) v = g.dist p q := by
    rw [←hl,c.affine_length g.met hg]
    have hz : c.finish - c.start = 1 := by rw [h0,h1,sub_zero]
    rw [hz,one_mul]
    let V : M → ℝ := fun x => speed (E := E) (g.G.form x) v
    exact congrArg V hp.symm
  obtain ⟨a,b,ha,hb,hg⟩ := hg
  rw [h0] at ha
  rw [h1] at hb hq
  have ha' : (0:ℝ) ∈ Ioo a b := ⟨ha,zero_lt_one.trans hb⟩
  have hb' : (1:ℝ) ∈ Ioo a b := ⟨ha.trans zero_lt_one,hb⟩
  have H := maximalGeodesic_maximal g.D g.reg _ isOpen_Ioo ordConnected_Ioo ha' hg hi
  have heq : g.exp p v = q := (H.2 hb').trans hq
  refine ⟨v,⟨ht,H.1 hb',?_⟩,heq⟩
  change ∀ P : g.T.CausalChainWithin univ p (g.exp p v), P.length ≤ speed (E := E) (g.G.form p) v
  rw [heq,he]
  exact fun P => g.chain_le_dist h P

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
